import Econometrics.Sharp
import Econometrics.Single

/-! Positive amplitudes and two distinct positive frequencies. -/
noncomputable section
open Real MeasureTheory Finset
namespace Identification
open Quad Link

structure Duo (L : Link) where
  p : ℝ
  q : ℝ
  A : ℝ
  B : ℝ
  hp : 0 < p
  hq : p < q
  ha : 0 < A
  hb : 0 < B
  eqn : ∀ z, L.odds z = A * exp (p*z) + B * exp (q*z)

namespace Duo
variable {L : Link} (E : Duo L)

def spec : Spectrum L 2 where
  pos := by decide
  freq := ![E.p,E.q]
  amp := ![E.A,E.B]
  ne i := by fin_cases i; exact E.ha.ne'; exact E.hb.ne'
  inc i := by fin_cases i; exact E.hp; exact E.hp.trans E.hq
  inj := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [E.hq.ne,Ne.symm E.hq.ne] at h ⊢
  eqn z := by simp [E.eqn,Fin.sum_univ_succ]

theorem upper (E : Duo L) : L.Identifies (grid 4) := E.spec.sufficient

theorem no_pair (E : Duo L) : ¬ L.Possible 2 := by
  rintro ⟨X,hX⟩
  have h := L.shift_product hX 1 1
  simp only [E.eqn,mul_add,mul_one,mul_zero,exp_add,exp_zero,mul_one] at h
  have he := (mul_pos (mul_pos E.ha E.hb) (sq_pos_of_ne_zero
    (show exp E.p - exp E.q ≠ 0 from sub_ne_zero.mpr (exp_lt_exp.mpr E.hq).ne))).ne'
  apply he
  linear_combination h

def mix6 (x y z : ℝ) : Fin 6 → ℝ := ![x,y,z,y*z,x*z,x*y]

theorem mixed_cells (L : Link) (X : Fin 3 → ℝ) (b a : ℝ) :
    L.cell X b a ∘ six = L.cell X b a (emptyPath 3) •
      mix6 (L.odds (a + X 0*b)) (L.odds (a + X 1*b)) (L.odds (a + X 2*b)) := by
  have tr (z : ℝ) : bern (L.F z) true = (1-L.F z) * L.odds z :=
    (mul_div_cancel₀ _ (sub_pos.mpr (L.hi _)).ne').symm
  have fl (z : ℝ) : bern (L.F z) false = 1-L.F z := rfl
  ext i
  have hi : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [Function.comp_apply, show six 5 = ![true,true,false] from rfl] <;>
    simp [six,emptyPath,mix6,cell,Fin.prod_univ_succ,tr,fl] <;> ring!

theorem mixed_score (L : Link) (X : Fin 3 → ℝ) (b a : ℝ) (w : Fin 6 → ℝ) :
    pairing w (L.cell X b a ∘ six) = L.cell X b a (emptyPath 3) *
      pairing w (mix6 (L.odds (a + X 0*b)) (L.odds (a + X 1*b)) (L.odds (a + X 2*b))) := by
  rw [mixed_cells]
  simp only [pairing, Pi.smul_apply, smul_eq_mul,Finset.mul_sum]
  apply sum_congr rfl; intros; ring

theorem no_equal_laws {X : Fin 3 → ℝ} {b c : ℝ} (w : Fin 6 → ℝ)
    (hb : ∀ a, pairing w (L.cell X b a ∘ six) = 0)
    (hc : ∀ a, pairing w (L.cell X c a ∘ six) < 0)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (∀ y, L.law X b μ y = L.law X c ν y) → False := by
  intro h
  have hi (r : ℝ) (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (i : Fin 6) :
      Integrable (fun a => w i * L.cell X r a (six i)) ρ :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Outcome 3 => ℝ) (six i)).integrable_comp
      ((L.regular X).integrable r id continuous_id ρ)).const_mul _
  have he (r : ℝ) (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
      (∫ a, pairing w (L.cell X r a ∘ six) ∂ρ) = pairing w (L.law X r ρ ∘ six) := by
    simp only [pairing,Function.comp_apply,law,
      integral_finset_sum _ (fun i _ => hi r ρ i),integral_mul_left]
  have hz : (∫ a, pairing w (L.cell X c a ∘ six) ∂ν) = 0 := by
    rw [he,← (show L.law X b μ = L.law X c ν from funext h),← he]
    simp only [hb,integral_zero]
  have hint : Integrable (fun a => pairing w (L.cell X c a ∘ six)) ν :=
    integrable_finset_sum _ (fun i _ => hi c ν i)
  have hn : (fun a => -pairing w (L.cell X c a ∘ six)) =ᵐ[ν] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (Filter.eventually_of_forall fun a => (neg_pos.mpr (hc a)).le) hint.neg).mp
      (by rw [integral_neg,hz,neg_zero])
  obtain ⟨a,ha⟩ := hn.exists
  exact (neg_pos.mpr (hc a)).ne' ha
end Duo
end Identification
