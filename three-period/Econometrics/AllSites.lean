import Econometrics.TailScore
noncomputable section
open Real MeasureTheory
namespace Identification.Tail
open Link Duo
variable {L : Link} {X : Fin 3 → ℝ} {p q : ℝ}

theorem perm_law (L : Link) (X : Fin 3 → ℝ) (b : ℝ) (μ : Measure ℝ)
    (σ : Equiv.Perm (Fin 3)) (y : Outcome 3) :
    L.law (X ∘ σ) b μ y = L.law X b μ (y ∘ σ.symm) := by
  apply integral_congr_ae
  apply Filter.eventually_of_forall
  intro a
  simpa [cell] using Equiv.prod_comp σ
    (fun i => bern (L.F (a + X i*b)) ((y ∘ σ.symm) i))

theorem neg_law (L : Link) (X : Fin 3 → ℝ) (b : ℝ) (μ : Measure ℝ) (y : Outcome 3) :
    L.law (-X) (-b) μ y = L.law X b μ y := by
  simp [law,cell]

theorem odds_order (L : Link) (X : Fin 3 → ℝ) (b : ℝ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {i j : Fin 3} (h : X i * b < X j * b) :
    L.law X b μ (single i) < L.law X b μ (single j) := by
  have hint (y : Outcome 3) : Integrable (fun a => L.cell X b a y) μ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Outcome 3 => ℝ) y).integrable_comp
      ((L.regular X).integrable b id continuous_id μ)
  have hp (a) : 0 < L.cell X b a (single j) - L.cell X b a (single i) := by
    rw [sub_pos,single_odds,single_odds]
    exact mul_lt_mul_of_pos_left (L.odds_mono (add_lt_add_left h _)) (L.empty_pos _ _ _)
  have hu : Function.support (fun a => L.cell X b a (single j) - L.cell X b a (single i)) =
      Set.univ := Set.eq_univ_of_forall (fun a => (hp a).ne')
  rw [law,law,← sub_pos,← integral_sub (hint _) (hint _),
    integral_pos_iff_support_of_nonneg (fun a => (hp a).le) ((hint _).sub (hint _)), hu]
  simp

theorem Shape.positive (S : Shape L p q) (hx : Function.Injective X)
    {b c : ℝ} (hb : c < b) (hc : 0 ≤ c)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ y, L.law X b μ y = L.law X c ν y) : False := by
  let σ := Tuple.sort (-X)
  let Z := (-X) ∘ σ
  have hm : Monotone Z := Tuple.monotone_sort _
  have hi : Function.Injective Z := (show Function.Injective (-X) from
    fun _ _ e => hx (neg_injective e)).comp σ.injective
  have hs : StrictMono Z := fun _ _ e => (hm e.le).lt_of_ne (hi.ne e.ne)
  apply S.separate Z (hs (show (0:Fin 3) < 1 by decide))
    (hs (show (1:Fin 3) < 2 by decide)) hb hc μ ν
  intro y
  rw [show -Z = X ∘ σ by ext i; simp [Z],perm_law,perm_law,h]

theorem Shape.ordered (S : Shape L p q) (hx : Function.Injective X)
    {b c : ℝ} (hb : c < b)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ y, L.law X b μ y = L.law X c ν y) : False := by
  rcases le_or_gt 0 c with hc|hc
  · exact S.positive hx hb hc μ ν h
  rcases le_or_gt b 0 with he|he
  · apply S.positive (X := -X) (fun _ _ e => hx (neg_injective e))
      (neg_lt_neg hb) (neg_nonneg.mpr he) ν μ
    intro y; rw [neg_law,neg_law,h]
  have impossible (i j) (hij : X i < X j) : False := by
    have k := odds_order L X b μ (mul_lt_mul_of_pos_right hij he)
    rw [h,h] at k
    exact k.not_le (odds_order L X c ν (mul_lt_mul_of_neg_right hij hc)).le
  rcases lt_or_gt_of_ne (hx.ne (show (0:Fin 3) ≠ 1 by decide)) with e|e
  · exact impossible _ _ e
  · exact impossible _ _ e

theorem Shape.all_sites (S : Shape L p q) (hx : Function.Injective X) : L.Identifies X := by
  rw [identifies_iff]
  intro b c μ ν _ _ he
  rcases lt_trichotomy c b with h|h|h
  · exact (S.ordered hx h μ ν he).elim
  · exact h.symm
  · exact (S.ordered hx h ν μ (fun i => (he i).symm)).elim

end Identification.Tail
