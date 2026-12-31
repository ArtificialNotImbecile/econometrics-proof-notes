import Econometrics.Slow

noncomputable section
open Real Set Topology Filter
namespace Identification.Tail
open Link Quad Duo
variable {L : Link} {X : Fin 3 → ℝ} {p q A H x y s : ℝ} {w : Fin 6 → ℝ}

namespace Bridge
variable (B : Bridge L p q A H)

def D (t : ℝ) := B.d*A*H+B.v*H*exp (-p*t)-B.u*A*exp (-q*t)
def c := -(B.u+B.v)/(B.d*A*H)
def k := -(B.c*B.v*H)/(B.d*A*H)

theorem D_lim (T : Ends L p q A H) : Tendsto B.D atTop (𝓝 (B.d*A*H)) := by
  simpa only [D,mul_zero,add_zero,sub_zero] using
    (((small_exp (neg_lt_zero.mpr T.hp)).const_mul (B.v*H)).const_add (B.d*A*H)).sub
      ((small_exp (neg_lt_zero.mpr T.hq)).const_mul (B.u*A))

theorem inv_eq (t : ℝ) : (L.odds t)⁻¹*B.D t = exp (-q*t)*(B.d*A-B.u*exp (-p*t)) := by
  have h := L.odds_pos t
  simp only [D,neg_mul,exp_neg]
  field_simp
  linear_combination (exp (p*t)*exp (q*t))*B.eqn t

theorem inv_first (T : Ends L p q A H) (hpq : p < q) (hd : 0 < B.d) :
    Tendsto (fun t => ((L.odds t)⁻¹-H⁻¹*exp (-q*t))/exp ((-q-p)*t)) atTop (𝓝 B.c) := by
  have h := ((small_exp (sub_neg.mpr hpq)).const_mul (B.u*A/H)).const_add (-(B.u+B.v))
  simp only [mul_zero,add_zero] at h
  apply quotient_limit h (B.D_lim T) (mul_pos (mul_pos hd T.ha) T.hh).ne'
  intro t
  rw [div_mul_eq_mul_div _ _ (B.D t),eq_div_iff (exp_pos _).ne',sub_mul _ _ (B.D t),B.inv_eq]
  have hh := T.hh
  simp only [D,sub_mul,neg_mul,exp_sub,exp_neg]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem inv_second (T : Ends L p q A H) (hl : 2*p < q) (hd : 0 < B.d) :
    Tendsto (fun t => ((L.odds t)⁻¹-
      (H⁻¹*exp (-q*t)+B.c*exp ((-q-p)*t)))/exp ((-q-2*p)*t)) atTop (𝓝 B.k) := by
  have hpq : p < q := by linarith [T.hp]
  have h := (((small_exp (sub_neg.mpr hl)).const_mul (B.u*A/H)).add
    ((small_exp (sub_neg.mpr hpq)).const_mul (B.c*B.u*A))).const_add (-(B.c*B.v*H))
  simp only [mul_zero,add_zero] at h
  apply quotient_limit h (B.D_lim T) (mul_pos (mul_pos hd T.ha) T.hh).ne'
  intro t
  rw [div_mul_eq_mul_div _ _ (B.D t),eq_div_iff (exp_pos _).ne',sub_mul _ _ (B.D t),B.inv_eq]
  have hc : B.c*(B.d*A*H) = -(B.u+B.v) :=
    div_mul_cancel₀ _ (mul_pos (mul_pos hd T.ha) T.hh).ne'
  have hh := T.hh
  simp only [D,sub_mul,neg_mul,show 2*p*t = p*t+p*t by ring,exp_sub,exp_neg,exp_add]
  field_simp
  linear_combination (H^2*exp (p*t)^4*exp (q*t)^6) * hc

theorem odds_second (T : Ends L p q A H) (hpq : p < q) (hd : 0 < B.d) :
    Tendsto (fun t => (L.odds t-H*exp (q*t))/exp ((q-p)*t)) atTop
      (𝓝 ((B.u+B.v)*H/(B.d*A))) := by
  have h := (tendsto_const_nhds (x := (B.u+B.v)*H)).sub
    ((small_exp (sub_neg.mpr hpq)).const_mul (B.u*A))
  have d := (tendsto_const_nhds (x := B.d*A)).sub
    ((small_exp (neg_lt_zero.mpr T.hp)).const_mul B.u)
  simp only [mul_zero,sub_zero] at h d
  apply quotient_limit h d (mul_pos hd T.ha).ne'
  intro t
  rw [div_mul_eq_mul_div,eq_div_iff (exp_pos _).ne']
  simp only [sub_mul,neg_mul,exp_sub,exp_neg]
  field_simp
  linear_combination B.eqn t
end Bridge

end Identification.Tail
