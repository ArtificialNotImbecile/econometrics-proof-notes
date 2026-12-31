import Econometrics.ExactHull
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! A bounded test that has no quantifiers over probability measures.
For n cells at most n pairs of real intercepts suffice. The only
mixing weights to check are computed from a matrix of cell differences. -/
noncomputable section
open MeasureTheory Set FiniteDimensional Matrix
open scoped ENNReal Matrix
namespace Identification
variable {Y J : Type} [Fintype Y] [Nonempty Y] [Fintype J]

def Identified (f : ℝ → ℝ → Y → ℝ) :=
  ∀ (b c : ℝ) (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
    (∫ a, f b a ∂μ) = (∫ a, f c a ∂ν) → b = c

structure Regular (f : ℝ → ℝ → Y → ℝ) : Prop where
  cont : ∀ b, Continuous (f b)
  bound : ∀ b a, ‖f b a‖ ≤ 1
  mass : ∀ b a, ∑ y, f b a y = 1

def atomic (a w : J → ℝ) : Measure ℝ := ∑ i, ENNReal.ofReal (w i) • Measure.dirac (a i)

theorem prob_atomic (a w : J → ℝ) (h : ∀ i, 0 < w i) (h1 : ∑ i, w i = 1) :
    IsProbabilityMeasure (atomic a w) := by
  constructor
  rw [atomic, Measure.finset_sum_apply]
  simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (h i).le), h1, ENNReal.ofReal_one]

variable {f : ℝ → ℝ → Y → ℝ}

theorem Regular.integrable {Ω : Type} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [OpensMeasurableSpace Ω] (hf : Regular f) (b : ℝ) (g : Ω → ℝ) (hg : Continuous g)
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    Integrable (fun z => f b (g z)) μ := by
  exact (integrable_const (μ := μ) (1:ℝ)).mono' ((hf.cont b).comp hg).aestronglyMeasurable
    (Filter.eventually_of_forall fun z => hf.bound b (g z))

theorem atomic_integral (hf : Regular f) (b : ℝ) (a w : J → ℝ) (hw : ∀ i, 0 < w i) :
    (∫ x, f b x ∂atomic a w) = ∑ i, w i • f b (a i) := by
  rw [atomic, integral_finset_sum_measure]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw i).le]
  · intro i _
    exact (hf.integrable b id continuous_id (Measure.dirac (a i))).smul_measure
      ENNReal.ofReal_ne_top

def translated (z : J → Y → ℝ) : Matrix Y J ℝ := fun y i => 1 + z i y

theorem translated_apply (z : J → Y → ℝ) (w : J → ℝ) :
    translated z *ᵥ w = (∑ i, w i) • (1 : Y → ℝ) + ∑ i, w i • z i := by
  ext y
  simp only [translated, mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, Pi.one_apply,
    Finset.sum_apply, smul_eq_mul, mul_one, add_mul, one_mul, Finset.sum_add_distrib]
  simp only [mul_comm]

theorem translated_independent {z : J → Y → ℝ} (ha : AffineIndependent ℝ z)
    (hz : ∀ i, ∑ y, z i y = 0) : LinearIndependent ℝ (fun i => (translated z)ᵀ i) := by
  rw [Fintype.linearIndependent_iff]
  intro w hw
  have he : translated z *ᵥ w = 0 := by
    ext y
    have := congrFun hw y
    simpa only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.transpose_apply, Pi.zero_apply, mul_comm] using this
  rw [translated_apply] at he
  have hmass : ∑ i, w i = 0 := by
    have h := congrArg (fun v : Y → ℝ => ∑ y, v y) he
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Pi.zero_apply,
      Finset.sum_apply, Finset.sum_add_distrib, Finset.sum_const_zero] at h
    rw [Finset.sum_comm (f := fun y i => w i * z i y)] at h
    simp only [← Finset.mul_sum, hz, mul_zero, Finset.sum_const_zero, add_zero,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (by positivity)
  rw [hmass, zero_smul, zero_add] at he
  exact fun i => ha.eq_zero_of_sum_eq_zero hmass he i (Finset.mem_univ _)

def gram (z : J → Y → ℝ) := (translated z)ᴴ * translated z

variable [DecidableEq J]

def weights (z : J → Y → ℝ) := (gram z)⁻¹ *ᵥ ((translated z)ᴴ *ᵥ 1)

theorem recover {z : J → Y → ℝ} {w : J → ℝ}
    (hi : LinearIndependent ℝ (fun i => (translated z)ᵀ i))
    (hw : ∑ i, w i = 1) (h0 : ∑ i, w i • z i = 0) :
    IsUnit (gram z).det ∧ weights z = w := by
  have he : translated z *ᵥ w = 1 := by rw [translated_apply, hw, h0, one_smul, add_zero]
  have hgram : IsUnit (gram z).det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    intro x y hxy
    have h : gram z *ᵥ (x-y) = 0 := by rw [mulVec_sub, hxy, sub_self]
    have h' := (Matrix.conjTranspose_mul_self_mulVec_eq_zero (translated z) (x-y)).mp h
    rw [mulVec_sub, sub_eq_zero] at h'
    exact Matrix.mulVec_injective_iff.mpr hi h'
  refine ⟨hgram, ?_⟩
  have hc : (translated z)ᴴ *ᵥ 1 = gram z *ᵥ w := by rw [gram, ← mulVec_mulVec, he]
  rw [weights, hc, mulVec_mulVec, Matrix.nonsing_inv_mul _ hgram, one_mulVec]

end Identification
