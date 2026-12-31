import Econometrics.Classify

noncomputable section
open Real Set Topology Filter
namespace Identification.Tail
open Link Quad Duo
variable {L : Link} {X : Fin 3 → ℝ} {p q A H x y s : ℝ} {w : Fin 6 → ℝ}

open MeasureTheory

def reverse (L : Link) : Link where
  F z := 1-L.F (-z)
  cont := continuous_const.sub (L.cont.comp continuous_neg)
  lo z := sub_pos.mpr (L.hi _)
  hi z := sub_lt_self _ (L.lo _)
  mono := fun _ _ h => sub_lt_sub_left (L.mono (neg_lt_neg h)) _
  left := by
    simpa only [Function.comp_def,sub_self] using
      (L.right.comp tendsto_neg_atBot_atTop).const_sub (1:ℝ)
  right := by
    simpa only [Function.comp_def,sub_zero] using
      (L.left.comp tendsto_neg_atTop_atBot).const_sub (1:ℝ)

theorem reverse_odds (L : Link) (z : ℝ) : (reverse L).odds z = (L.odds (-z))⁻¹ := by
  simp [odds,reverse,inv_div]

theorem reverse_ends (T : Ends L p q A H) : Ends (reverse L) q p H⁻¹ A⁻¹ := by
  refine ⟨T.hq,T.hp,inv_pos.mpr T.hh,inv_pos.mpr T.ha,?_,?_⟩
  · simpa only [reverse_odds,Function.comp_def,neg_mul,mul_neg,neg_neg] using
      T.inv.comp tendsto_neg_atBot_atTop
  · simpa only [reverse_odds,Function.comp_def,mul_neg,exp_neg,inv_div,div_eq_mul_inv,mul_comm,mul_inv,inv_inv]
      using (T.lo.inv₀ T.ha.ne').comp tendsto_neg_atTop_atBot

theorem reverse_law {n : ℕ} (L : Link) (Z : Fin n → ℝ) (b : ℝ)
    (μ : Measure ℝ) (y : Outcome n) :
    L.law Z (-b) (Measure.map Neg.neg μ) y =
      (reverse L).law Z b μ (fun i => !(y i)) := by
  unfold law
  have hc : Continuous (fun a => L.cell Z (-b) a y) :=
    (continuous_apply y).comp ((L.regular Z).cont (-b))
  rw [integral_map continuous_neg.measurable.aemeasurable hc.aestronglyMeasurable]
  apply integral_congr_ae
  refine eventually_of_forall fun a => ?_
  apply Finset.prod_congr rfl
  intro i _
  cases h : y i <;> simp [h,bern,reverse,neg_add,mul_neg,add_comm]

theorem reverse_id {n : ℕ} {Z : Fin n → ℝ} (hi : L.Identifies Z) :
    (reverse L).Identifies Z := by
  rw [identifies_iff] at hi ⊢
  intro b c μ ν _ _ h
  haveI : IsProbabilityMeasure (Measure.map Neg.neg μ) :=
    isProbabilityMeasure_map continuous_neg.measurable.aemeasurable
  haveI : IsProbabilityMeasure (Measure.map Neg.neg ν) :=
    isProbabilityMeasure_map continuous_neg.measurable.aemeasurable
  apply neg_injective
  apply hi (-b) (-c) (Measure.map Neg.neg μ) (Measure.map Neg.neg ν)
  intro y
  rw [reverse_law,reverse_law,h]

/-- The global three-period criterion for distinct exponential rates. -/
theorem identifies_iff_shape (T : Ends L p q A H) (hne : p ≠ q) :
    L.Identifies X ↔ Function.Injective X ∧ Nonempty (Shape L p q) := by
  rcases lt_or_gt_of_ne hne with h|h
  · exact increasing_rates T h
  refine ⟨fun hi => ?_,fun ⟨hx,⟨S⟩⟩ => S.all_sites hx⟩
  obtain ⟨hx,⟨S⟩⟩ := (increasing_rates (reverse_ends T) h).mp (reverse_id hi)
  refine ⟨hx,⟨⟨S.C⁻¹,-S.t,T.hp,T.hq,inv_pos.mpr S.hc,?_⟩⟩⟩
  intro z
  have he := congrArg Inv.inv (S.eqn (-z))
  simpa only [reverse_odds,neg_neg,inv_inv,mul_inv,reciprocal,neg_sub,sub_neg_eq_add,add_comm]
    using he

theorem no_two (T : Ends L p q A H) (hne : p ≠ q) : ¬ L.Possible 2 := by
  rintro ⟨X,h⟩
  have hinj := ((identifies_iff_shape T hne).mp (extend h (X 0))).1
  exact (show (0 : Fin 3) ≠ 1 by decide) (hinj rfl)

theorem three_minimum (S : Shape L p q) (T : Ends L p q A H) (hne : p ≠ q) :
    L.Minimum 3 := by
  apply sharp (no_two T hne)
  refine ⟨![0,1,2],S.all_sites ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num

theorem minimum_iff_shape (T : Ends L p q A H) (hne : p ≠ q) :
    L.Minimum 3 ↔ Nonempty (Shape L p q) := by
  refine ⟨fun h => ?_,fun ⟨S⟩ => three_minimum S T hne⟩
  obtain ⟨X,hX⟩ := h.1
  exact ((identifies_iff_shape T hne).mp hX).2

end Identification.Tail
