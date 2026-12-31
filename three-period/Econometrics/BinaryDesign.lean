import Econometrics.Criterion
import Mathlib.Algebra.BigOperators.Fin

/-! Known strictly increasing links and arbitrary bounded finite designs.
Conditional probabilities are products of Bernoulli probability masses. -/
noncomputable section
open MeasureTheory Filter Finset
open scoped Topology
namespace Identification

structure Link where
  F : ℝ → ℝ
  cont : Continuous F
  lo : ∀ z, 0 < F z
  hi : ∀ z, F z < 1
  mono : StrictMono F
  left : Tendsto F atBot (𝓝 0)
  right : Tendsto F atTop (𝓝 1)

namespace Link
variable (L : Link) {T : ℕ}
abbrev Outcome (T : ℕ) := Fin T → Bool

def bern (p : ℝ) (y : Bool) := if y then p else 1-p
def cell (X : Fin T → ℝ) (b a : ℝ) (y : Outcome T) :=
  ∏ i, bern (L.F (a + X i * b)) (y i)

theorem regular (X : Fin T → ℝ) : Regular (L.cell X) where
  cont b := by
    apply continuous_pi
    intro y
    apply continuous_finset_prod
    intro i _
    unfold bern
    split_ifs
    · exact L.cont.comp (continuous_id.add continuous_const)
    · exact continuous_const.sub (L.cont.comp (continuous_id.add continuous_const))
  bound b a := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro y
    have h (i : Fin T) : bern (L.F (a + X i*b)) (y i) ∈ Set.Icc (0:ℝ) 1 := by
      have hl := L.lo (a+X i*b)
      have hh := L.hi (a+X i*b)
      unfold bern
      split_ifs <;> constructor <;> linarith
    unfold cell
    rw [Real.norm_of_nonneg (prod_nonneg (fun i _ => (h i).1))]
    exact prod_le_one (fun i _ => (h i).1) (fun i _ => (h i).2)
  mass b a := by
    have e := Finset.prod_univ_sum (fun _ : Fin T => (univ : Finset Bool))
      (fun i y => bern (L.F (a + X i*b)) y)
    have hsum : ∀ z, ∑ y : Bool, bern (L.F z) y = 1 := by
      intro z
      simp [Fintype.sum_bool, bern]
    simpa only [hsum, prod_const_one, Fintype.piFinset_univ, cell] using e.symm

/-- The law consists of the probabilities of all ordered binary paths. -/
def law (X : Fin T → ℝ) (b : ℝ) (μ : Measure ℝ) (y : Outcome T) :=
  ∫ a, L.cell X b a y ∂μ

theorem coord (X : Fin T → ℝ) (b : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] (y : Outcome T) :
    L.law X b μ y = (∫ a, L.cell X b a ∂μ) y :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Outcome T => ℝ) y).integral_comp_comm
    ((L.regular X).integrable b id continuous_id μ)

def Identifies (X : Fin T → ℝ) := Identified (L.cell X)
def Possible (T : ℕ) := ∃ X : Fin T → ℝ, L.Identifies X
def Minimum (T : ℕ) := L.Possible T ∧ ∀ n : ℕ, n < T → ¬ L.Possible n

theorem identifies_iff (X : Fin T → ℝ) :
    L.Identifies X ↔ ∀ b c (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
    (∀ y, L.law X b μ y = L.law X c ν y) → b = c := by
  unfold Identifies Identified
  constructor
  · intro h b c μ ν _ _ he
    apply h b c μ ν
    ext y; rw [← L.coord, ← L.coord, he]
  · intro h b c μ ν _ _ he
    apply h b c μ ν; intro y; rw [L.coord, L.coord, he]

theorem test (X : Fin T → ℝ) :
    L.Identifies X ↔ ∀ b c, b ≠ c → ∀ k, k ≤ 2^T →
      ∀ x : Fin k → ℝ × ℝ, ¬ Witness (L.cell X) b c x := by
  rw [Identifies, criterion (L.regular X)]
  simp only [Passes, Outcome, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

theorem minimum_iff (T : ℕ) :
    L.Minimum T ↔ (∃ X : Fin T → ℝ, Passes (L.cell X)) ∧
      ∀ n < T, ∀ X : Fin n → ℝ, ¬ Passes (L.cell X) := by
  simp only [Minimum, Possible, Identifies, criterion (L.regular _), not_exists]

theorem constant_fails (X : Fin T → ℝ) (x : ℝ) (h : ∀ i, X i = x) : ¬ L.Identifies X := by
  intro hi
  have he := hi 0 1 (Measure.dirac x) (Measure.dirac 0)
  rw [integral_dirac, integral_dirac] at he
  apply zero_ne_one (α := ℝ)
  exact he (by funext y; simp [cell,h])

theorem lower_two (n : ℕ) (hn : n < 2) : ¬ L.Possible n := by
  rintro ⟨X,hX⟩
  interval_cases n
  · exact L.constant_fails X 0 (fun i => Fin.elim0 i) hX
  · exact L.constant_fails X (X 0) (fun i => by fin_cases i; rfl) hX

end Link
end Identification
