import Econometrics.Ratio
noncomputable section
open Real Set
namespace Identification.Tail

def area (a b c d e f : ℝ) := (c-b)*(e-d)-(b-a)*(f-e)

theorem area_add (a b c d e f u v w : ℝ) :
    area a b c (d+u) (e+v) (f+w) = area a b c d e f + area a b c u v w := by
  unfold area
  ring

theorem area_mul {a b c d e f : ℝ} (hd : 0 < d) (he : 0 < e) (hf : 0 < f) :
    area (a*d) (b*e) (c*f) d e f = d*e*f * area a b c (-d⁻¹) (-e⁻¹) (-f⁻¹) := by
  unfold area
  field_simp
  ring

variable {x y z : ℝ}
theorem bows {g h : ℝ → ℝ} (hg : ConvexOn ℝ univ g)
    (ch : StrictConvexOn ℝ univ h)
    (hxy : x < y) (hyz : y < z) (hl : g x < g y) (hr : h y < h x) :
    0 < area (g x) (g y) (g z) (-h x) (-h y) (-h z) := by
  have h₁ := (div_le_div_iff (sub_pos.mpr hxy) (sub_pos.mpr hyz)).mp
    (hg.slope_mono_adjacent (mem_univ _) (mem_univ _) hxy hyz)
  have h₂ := (div_lt_div_iff (sub_pos.mpr hxy) (sub_pos.mpr hyz)).mp
    (ch.slope_strict_mono_adjacent (mem_univ _) (mem_univ _) hxy hyz)
  have h₃ := mul_le_mul_of_nonneg_right h₁ (sub_pos.mpr hr).le
  have h₄ := mul_lt_mul_of_pos_right h₂ (sub_pos.mpr hl)
  apply pos_of_mul_pos_left _ (sub_pos.mpr hxy).le
  unfold area
  linarith only [h₃,h₄]

theorem bows_right {g h : ℝ → ℝ} (hg : StrictConvexOn ℝ univ g)
    (ch : ConvexOn ℝ univ h)
    (hxy : x < y) (hyz : y < z) (hl : g x < g y) (hr : h y < h x) :
    0 < area (g x) (g y) (g z) (-h x) (-h y) (-h z) := by
  have h₁ := (div_lt_div_iff (sub_pos.mpr hxy) (sub_pos.mpr hyz)).mp
    (hg.slope_strict_mono_adjacent (mem_univ _) (mem_univ _) hxy hyz)
  have h₂ := (div_le_div_iff (sub_pos.mpr hxy) (sub_pos.mpr hyz)).mp
    (ch.slope_mono_adjacent (mem_univ _) (mem_univ _) hxy hyz)
  have h₃ := mul_lt_mul_of_pos_right h₁ (sub_pos.mpr hr)
  have h₄ := mul_le_mul_of_nonneg_right h₂ (sub_pos.mpr hl).le
  apply pos_of_mul_pos_left _ (sub_pos.mpr hxy).le
  unfold area
  linarith only [h₃,h₄]

theorem exp_strict {a : ℝ} (ha : a ≠ 0) :
    StrictConvexOn ℝ univ (fun s => exp (a*s)) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ h u v hu hv he
  have k := strictConvexOn_exp.2 (mem_univ (a*x)) (mem_univ (a*y))
    (fun e => h (mul_left_cancel₀ ha e)) hu hv he
  simp only [smul_eq_mul] at k ⊢
  rwa [show a*(u*x+v*y) = u*(a*x)+v*(a*y) by ring]

theorem split_sign {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hxy : x < y) (hyz : y < z) {f : ℝ → ℝ} (hf : ∀ t, 0 < f t) (hm : Monotone f)
    (hc : ConvexOn ℝ univ f) (hi : ConvexOn ℝ univ (fun t => (f t)⁻¹)) :
    let A := fun t => exp (p*t) * exp (q*t) * f t
    let B := fun t => exp (q*t)*(1+f t)
    0 < area (A x) (A y) (A z) (B x) (B y) (B z) := by
  let P := fun t => exp (p*t)
  let Q := fun t => exp (q*t)
  let R := fun t => exp (-q*t)
  have mp : StrictMono P := fun _ _ h => exp_lt_exp.mpr (mul_lt_mul_of_pos_left h hp)
  have mr : StrictAnti R := fun _ _ h => exp_lt_exp.mpr (mul_lt_mul_of_neg_left h (neg_lt_zero.mpr hq))
  have mi : Antitone (fun t => (f t)⁻¹) := fun a _ h => by simpa [one_div] using one_div_le_one_div_of_le (hf a) (hm h)
  have cp : StrictConvexOn ℝ univ P := exp_strict hp.ne'
  have cr : StrictConvexOn ℝ univ R := exp_strict (neg_ne_zero.mpr hq.ne')
  have cf := cp.convexOn.mul hc (fun _ _ => (exp_pos _).le) (fun t _ => (hf t).le)
    ((mp.monotone.monovary hm).monovaryOn _)
  have ci := cr.convexOn.mul hi (fun _ _ => (exp_pos _).le) (fun t _ => (inv_pos.mpr (hf t)).le)
    ((mr.antitone.monovary mi).monovaryOn _)
  have h₁ := bows cf cr hxy hyz
    ((mul_lt_mul_of_pos_right (mp hxy) (hf x)).trans_le (mul_le_mul_of_nonneg_left (hm hxy.le) (exp_pos _).le)) (mr hxy)
  have h₂ := bows_right cp ci hxy hyz (mp hxy)
    ((mul_lt_mul_of_pos_right (mr hxy) (inv_pos.mpr (hf y))).trans_le (mul_le_mul_of_nonneg_left (mi hxy.le) (exp_pos _).le))
  have eq (t) : R t = (Q t)⁻¹ := by simp [R,Q,neg_mul,exp_neg]
  simp only [Pi.mul_apply,eq,← mul_inv] at h₁ h₂
  have g (t) : 0 < Q t := exp_pos _
  have e (t) : 0 < Q t * f t := mul_pos (g _) (hf _)
  have H₁ := mul_pos (mul_pos (mul_pos (g x) (g y)) (g z)) h₁
  have H₂ := mul_pos (mul_pos (mul_pos (e x) (e y)) (e z)) h₂
  rw [← area_mul (g x) (g y) (g z)] at H₁
  rw [← area_mul (e x) (e y) (e z)] at H₂
  dsimp
  dsimp only [P,Q,area] at H₁ H₂
  unfold area
  linarith only [H₁,H₂]
end Identification.Tail
