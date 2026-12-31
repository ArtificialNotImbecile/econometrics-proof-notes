import Econometrics.FiniteClassification

noncomputable section
open Real Set Topology Filter
namespace Identification.Tail
open Link Quad Duo
variable {L : Link} {X : Fin 3 → ℝ} {p q A H x y s : ℝ} {w : Fin 6 → ℝ}

open MeasureTheory

/-- Candidate score computed from the six mixed probabilities. -/
def Shape.moment (S : Shape L p q) (Z : Fin 3 → ℝ) (law : Outcome 3 → ℝ) (b : ℝ) : ℝ :=
  pairing (S.w Z b) (law ∘ six)

/-- Orient the design for a nonnegative true slope c and order the sites of Z = -X.
The population slope is the greatest zero of the observed contrast. -/
theorem Shape.greatest_zero (S : Shape L p q) (Z : Fin 3 → ℝ) (h : Z 0 < Z 1)
    (k : Z 1 < Z 2) {c : ℝ} (hc : 0 ≤ c) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsGreatest {b : ℝ | S.moment Z (L.law (-Z) c μ) b = 0} c := by
  have hi (b : ℝ) (i : Fin 6) :
      Integrable (fun a => S.w Z b i * L.cell (-Z) c a (six i)) μ :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Outcome 3 => ℝ) (six i)).integrable_comp
      ((L.regular (-Z)).integrable c id continuous_id μ)).const_mul _
  have he (b : ℝ) : S.moment Z (L.law (-Z) c μ) b =
      ∫ a, pairing (S.w Z b) (L.cell (-Z) c a ∘ six) ∂μ := by
    simp only [moment,pairing,Function.comp_apply,law,
      integral_finset_sum _ (fun i _ => hi b i),integral_mul_left]
  constructor
  · change S.moment Z _ _ = 0
    rw [he]
    simp only [S.conditional,S.truth,mul_zero,neg_zero,integral_zero]
  intro b hb
  change S.moment Z _ _ = 0 at hb
  rw [he] at hb
  by_contra! eh
  have hn (a) : pairing (S.w Z b) (L.cell (-Z) c a ∘ six) < 0 := by
    rw [S.conditional]
    exact mul_neg_of_pos_of_neg (L.empty_pos _ _ _) (neg_neg_of_pos
      (mul_pos (sq_pos_of_pos S.hc) (mul_pos (mul_pos (exp_pos _) (exp_pos _))
       (S.alternative Z h k a b c eh hc))))
  have hint : Integrable (fun a => pairing (S.w Z b) (L.cell (-Z) c a ∘ six)) μ :=
    integrable_finset_sum _ (fun i _ => hi b i)
  have hz : (fun a => -pairing (S.w Z b) (L.cell (-Z) c a ∘ six)) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (eventually_of_forall fun a => (neg_pos.mpr (hn a)).le) hint.neg).mp
      (by rw [integral_neg,hb,neg_zero])
  obtain ⟨a,ha⟩ := hz.exists
  exact (neg_pos.mpr (hn a)).ne' ha

end Identification.Tail
