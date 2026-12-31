import Econometrics.AllSites

noncomputable section
open Real Set Filter Topology
namespace Identification.Tail
open Link Quad Duo
variable {L : Link} {p q A H : ℝ}

/-- Only the leading equivalents are assumed. -/
structure Ends (L : Link) (p q A H : ℝ) : Prop where
  hp : 0 < p
  hq : 0 < q
  ha : 0 < A
  hh : 0 < H
  lo : Tendsto (fun t => L.odds t / exp (p*t)) atBot (𝓝 A)
  hi : Tendsto (fun t => L.odds t / exp (q*t)) atTop (𝓝 H)

theorem at_neg {f : ℝ → ℝ}
    (h : Tendsto (fun t => f t / exp (p*t)) atBot (𝓝 A)) (x : ℝ) :
    Tendsto (fun t => f (t+x) / exp (p*t)) atBot (𝓝 (A * exp (p*x))) := by
  have hh := (h.comp (tendsto_atBot_add_const_right atBot x tendsto_id)).mul_const (exp (p*x))
  apply hh.congr'
  refine eventually_of_forall fun t => ?_
  simp only [Function.comp_apply,id_eq,mul_add,exp_add]
  field_simp
  ring

theorem at_pos {f : ℝ → ℝ}
    (h : Tendsto (fun t => f t / exp (p*t)) atTop (𝓝 A)) (x : ℝ) :
    Tendsto (fun t => f (t+x) / exp (p*t)) atTop (𝓝 (A * exp (p*x))) := by
  have hh := (h.comp (tendsto_atTop_add_const_right atTop x tendsto_id)).mul_const (exp (p*x))
  apply hh.congr'
  refine eventually_of_forall fun t => ?_
  simp only [Function.comp_apply,id_eq,mul_add,exp_add]
  field_simp
  ring

theorem Ends.left_at (T : Ends L p q A H) {x : ℝ} (hx : x < 0) (t : ℝ) :
    Tendsto (fun s => L.odds (t+x*s) / exp (p*(x*s))) atTop (𝓝 (A*exp (p*t))) := by
  simpa only [Function.comp_def, id_eq,add_comm _ t] using
    (at_neg T.lo t).comp (tendsto_id.const_mul_atTop_of_neg hx)

theorem Ends.right_at (T : Ends L p q A H) {x : ℝ} (hx : 0 < x) (t : ℝ) :
    Tendsto (fun s => L.odds (t+x*s) / exp (q*(x*s))) atTop (𝓝 (H*exp (q*t))) := by
  simpa only [Function.comp_def, id_eq,add_comm _ t] using
    (at_pos T.hi t).comp (tendsto_id.const_mul_atTop hx)

theorem Ends.inv (T : Ends L p q A H) :
    Tendsto (fun t => (L.odds t)⁻¹ / exp (-q*t)) atTop (𝓝 H⁻¹) := by
  simpa only [neg_mul,exp_neg,inv_div,inv_div_inv] using T.hi.inv₀ T.hh.ne'

theorem Ends.low_zero (T : Ends L p q A H) (z : ℝ) :
    Tendsto (fun t => L.odds (t+z)) atBot (𝓝 0) := by
  have h := (at_neg T.lo z).mul
    (tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot T.hp))
  simpa only [Function.comp_def,id_eq,mul_zero,div_mul_cancel₀ _ (exp_pos _).ne'] using h

theorem Ends.high_zero (T : Ends L p q A H) (z : ℝ) :
    Tendsto (fun t => (L.odds (t+z))⁻¹) atTop (𝓝 0) := by
  have h := (at_pos T.inv z).mul
    (tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr T.hq)))
  simpa only [Function.comp_def,id_eq,mul_zero,div_mul_cancel₀ _ (exp_pos _).ne'] using h

def test (w : Fin 6 → ℝ) (a b c : ℝ) := pairing w (mix6 a b c)
theorem test_eq (w : Fin 6 → ℝ) (a b c : ℝ) :
    test w a b c = w 0*a + w 1*b + w 2*c + w 3*(b*c) + w 4*(a*c) + w 5*(a*b) := by
  simp [test,pairing_six,mix6]
  ring

theorem test_con (w : Fin 6 → ℝ) {l : Filter ℝ} {a b c : ℝ} {f g h : ℝ → ℝ}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) (hh : Tendsto h l (𝓝 c)) :
    Tendsto (fun t => test w (f t) (g t) (h t)) l (𝓝 (test w a b c)) := by
  simp only [test_eq]
  exact (((((hf.const_mul _).add (hg.const_mul _)).add (hh.const_mul _)).add
      ((hg.mul hh).const_mul _)).add ((hf.mul hh).const_mul _)).add ((hf.mul hg).const_mul _)

def van (L : Link) (x y s : ℝ) (w : Fin 6 → ℝ) :=
  ∀ t, test w (L.odds (t+x*s)) (L.odds t) (L.odds (t+y*s)) = 0

theorem center {X : Fin 3 → ℝ} {s : ℝ} {w : Fin 6 → ℝ} (t : ℝ) :
    pairing w (L.cell X s (t-X 1*s) ∘ six) = L.cell X s (t-X 1*s) (emptyPath 3) *
    test w (L.odds (t+(X 0-X 1)*s)) (L.odds t) (L.odds (t+(X 2-X 1)*s)) := by
  rw [mixed_score,sub_add_cancel,show t-X 1*s+X 0*s=t+(X 0-X 1)*s by ring,
    show t-X 1*s+X 2*s=t+(X 2-X 1)*s by ring]
  rfl

theorem recenter {X : Fin 3 → ℝ} {s : ℝ} {w : Fin 6 → ℝ}
    (h : ∀ a, pairing w (L.cell X s a ∘ six) = 0) : van L (X 0-X 1) (X 2-X 1) s w := by
  intro t
  have hh := h (t-X 1*s)
  rw [center] at hh
  exact (mul_eq_zero.mp hh).resolve_left (L.empty_pos _ _ _).ne'

end Identification.Tail
