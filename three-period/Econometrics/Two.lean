import Econometrics.SeparationTest
import Mathlib.Topology.Instances.RealVectorSpace

/-! Sharp two-period classification, for a scalar common slope, all real
slopes, one fixed covariate path and unrestricted intercept distributions. -/
noncomputable section
open Real MeasureTheory
namespace Identification.Link

variable (L : Link)
def odds (z : ℝ) := L.F z / (1-L.F z)
def Logistic := ∃ k c : ℝ, 0 < k ∧ ∀ z, L.odds z = exp (c + k*z)

theorem odds_pos (z : ℝ) : 0 < L.odds z := div_pos (L.lo z) (sub_pos.mpr (L.hi z))
theorem odds_mono : StrictMono L.odds := by
  intro a b h
  rw [odds, odds, div_lt_div_iff (sub_pos.mpr (L.hi a)) (sub_pos.mpr (L.hi b))]
  linarith [L.mono h]

def pairPaths : Fin 2 → Outcome 2 := ![![true,false], ![false,true]]

theorem pair_mixed (X : Fin 2 → ℝ) : Mixed L X pairPaths := by
  constructor
  · intro i he
    have h := congrFun he i
    fin_cases i <;> simp [pairPaths,emptyPath] at h
  · intro i he
    have a := congrFun he 0
    have b := congrFun he 1
    fin_cases i <;> simp [pairPaths,fullPath] at a b
  · intro y h0 h1
    cases ha : y 0 <;> cases hb : y 1
    · exact (h0 (by ext i; fin_cases i <;> simp [emptyPath,ha,hb])).elim
    · exact ⟨1,by rw [show y = pairPaths 1 by ext i; fin_cases i <;> simp [pairPaths,ha,hb]]
                  intros; rfl⟩
    · exact ⟨0,by rw [show y = pairPaths 0 by ext i; fin_cases i <;> simp [pairPaths,ha,hb]]
                  intros; rfl⟩
    · exact (h1 (by ext i; fin_cases i <;> simp [fullPath,ha,hb])).elim

theorem shift_product {X : Fin 2 → ℝ} (hi : L.Identifies X)
    (z t : ℝ) : L.odds (z+t) * L.odds 0 = L.odds z * L.odds t := by
  have hx : X 1 - X 0 ≠ 0 := by
    intro he
    apply L.constant_fails X (X 0) _ hi
    intro i; fin_cases i
    · rfl
    · exact sub_eq_zero.mp he
  let b := t / (X 1 - X 0)
  obtain ⟨w,hw⟩ := tangent (L.pair_mixed X) hi b
  have hl (a : ℝ) : w 0 * L.odds a + w 1 * L.odds (a+t) = 0 := by
    have eq := hw.vanish (a-X 0*b)
    have ht : a-X 0*b+X 1*b = a+t := by
      have he : b * (X 1-X 0) = t := div_mul_cancel₀ _ hx
      linarith
    simp [pairing, pairPaths, Fin.sum_univ_succ, cell, bern, Fin.prod_univ_succ, ht] at eq
    apply mul_left_cancel₀ (mul_pos (sub_pos.mpr (L.hi a)) (sub_pos.mpr (L.hi (a+t)))).ne'
    unfold odds
    field_simp [ne_of_gt (sub_pos.mpr (L.hi a)), ne_of_gt (sub_pos.mpr (L.hi (a+t)))]
    linarith only [eq]
  have h0 := hl 0
  rw [zero_add] at h0
  have hn : w 1 ≠ 0 := by
    intro he
    rw [he, zero_mul, add_zero] at h0
    have h0' := (mul_eq_zero.mp h0).resolve_right (L.odds_pos _).ne'
    have hz : w = 0 := by ext i; fin_cases i <;> simp [h0',he]
    have h := hw.unit
    simp [hz] at h
  apply mul_left_cancel₀ hn
  linear_combination L.odds 0 * hl z - L.odds z * h0

theorem logistic_of_pair {X : Fin 2 → ℝ} (hi : L.Identifies X) : L.Logistic := by
  let g : ℝ →+ ℝ := {
    toFun := fun z => log (L.odds z) - log (L.odds 0)
    map_zero' := sub_self _
    map_add' := by
      intro x y
      have h := congrArg log (L.shift_product hi x y)
      rw [log_mul (L.odds_pos _).ne' (L.odds_pos _).ne',
          log_mul (L.odds_pos _).ne' (L.odds_pos _).ne'] at h
      dsimp only; linarith }
  have hc : Continuous g := by
    have ho : Continuous L.odds :=
      L.cont.div (continuous_const.sub L.cont) (fun z => (sub_pos.mpr (L.hi z)).ne')
    exact (ho.log (fun z => (L.odds_pos z).ne')).sub continuous_const
  refine ⟨g 1, log (L.odds 0), sub_pos.mpr (Real.log_lt_log (L.odds_pos 0)
    (L.odds_mono zero_lt_one)), ?_⟩
  intro z
  have he := map_real_smul g hc z 1
  simp only [smul_eq_mul,mul_one] at he
  change log (L.odds z) - log (L.odds 0) = z*g 1 at he
  rw [show log (L.odds 0) + g 1*z = log (L.odds z) by linarith, exp_log (L.odds_pos _)]

theorem path_pos {T : ℕ} (X : Fin T → ℝ) (b : ℝ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (y : Outcome T) : 0 < L.law X b μ y := by
  have hp (a) : 0 < L.cell X b a y := by
    apply Finset.prod_pos; intro i _
    unfold bern
    split_ifs
    · exact L.lo _
    · exact sub_pos.mpr (L.hi _)
  have hint : Integrable (fun a => L.cell X b a y) μ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Outcome T => ℝ) y).integrable_comp
      ((L.regular X).integrable b id continuous_id μ)
  have hu : Function.support (fun a => L.cell X b a y) = Set.univ :=
    Set.eq_univ_of_forall (fun a => (hp a).ne')
  rw [law, integral_pos_iff_support_of_nonneg (fun a => (hp a).le) hint, hu]
  simp

theorem pair_of_logistic (h : L.Logistic) {X : Fin 2 → ℝ} (hx : X 0 ≠ X 1) :
    L.Identifies X := by
  obtain ⟨k,c,hk,h⟩ := h
  let m := k*(X 1-X 0)
  have he (b a : ℝ) : L.cell X b a (pairPaths 1) =
      exp (m*b) * L.cell X b a (pairPaths 0) := by
    have ho : L.odds (a+X 1*b) = exp (m*b) * L.odds (a+X 0*b) := by
      rw [h, h, ← exp_add]
      congr 1
      dsimp [m]; ring
    rw [odds, odds, ← mul_div_assoc, div_eq_div_iff (sub_pos.mpr (L.hi _)).ne'
        (sub_pos.mpr (L.hi _)).ne'] at ho
    simp only [cell, pairPaths, Fin.prod_univ_succ, Fin.prod_univ_zero, bern]
    simp
    linarith only [ho]
  have hh (b) (μ : Measure ℝ) : L.law X b μ (pairPaths 1) =
      exp (m*b) * L.law X b μ (pairPaths 0) := by
    simp only [law,he,integral_mul_left]
  rw [identifies_iff]
  intro b b' μ ν _ _ hobs
  have H := hobs (pairPaths 1)
  rw [hh,hh,hobs (pairPaths 0)] at H
  exact mul_left_cancel₀ (mul_ne_zero hk.ne' (sub_ne_zero.mpr (Ne.symm hx)))
    (Real.exp_injective (mul_right_cancel₀ (L.path_pos X b' ν _).ne' H))

theorem two_iff (X : Fin 2 → ℝ) : L.Identifies X ↔ X 0 ≠ X 1 ∧ L.Logistic := by
  refine ⟨fun hi => ⟨?_, L.logistic_of_pair hi⟩,fun h => L.pair_of_logistic h.2 h.1⟩
  intro he
  apply L.constant_fails X (X 0) _ hi
  intro i; fin_cases i
  · rfl
  · exact he.symm

theorem minimum_two_iff : L.Minimum 2 ↔ L.Logistic := by
  constructor
  · rintro ⟨⟨X,hX⟩,_⟩
    exact L.logistic_of_pair hX
  · intro h
    exact ⟨⟨![0,1], L.pair_of_logistic h (by norm_num)⟩, L.lower_two⟩
end Identification.Link
