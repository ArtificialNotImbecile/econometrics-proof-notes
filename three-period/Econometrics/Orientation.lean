import Econometrics.Modes
noncomputable section
open Real Filter Finset
open scoped Topology
namespace Identification.Duo
open Quad Link
variable {L : Link} (E : Duo L)

def D (a x : ℝ) :=
  E.A*exp (E.p*a)*E.p*(x*E.scale x) + E.B*exp (E.q*a)*E.q*(x*E.scale x*E.rel x)

theorem diff (a x : ℝ) :
    HasDerivAt (fun b => L.odds (a+x*b)) (E.D a x) 1 := by
  have he (p : ℝ) : HasDerivAt (fun b => exp (p*(a+x*b)))
      (p*x * exp (p*a) * exp (p*x)) 1 := by
    convert ((((hasDerivAt_id' (1:ℝ)).const_mul x).const_add a).const_mul p).exp using 1
    simp only [mul_one,mul_add,Real.exp_add]; ring
  simp only [E.eqn]
  convert ((he E.p).const_mul E.A).add ((he E.q).const_mul E.B) using 1
  have heq : exp (E.q*x) = exp (E.p*x)*exp ((E.q-E.p)*x) := by
    rw [← exp_add]; congr 1; ring
  unfold D scale rel
  rw [heq]; ring

theorem linear_limit {A B : ℝ} (h : ∀ t : ℝ, 0 < t → 0 ≤ A+t*B) : 0 ≤ A ∧ 0 ≤ B := by
  have hi : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hm : Continuous (fun t : ℝ => A+t*B) := by fun_prop
  have hn : Continuous (fun t : ℝ => B+t*A) := by fun_prop
  have hb (t : ℝ) (ht : 0 < t) : 0 ≤ B+t*A := by
    have he := mul_nonneg ht.le (h _ (inv_pos.mpr ht))
    rw [mul_add,← mul_assoc,mul_inv_cancel ht.ne',one_mul,add_comm] at he
    exact he
  constructor
  · simpa using ge_of_tendsto (hm.continuousWithinAt (s := Set.Ioi 0) (x := 0)) (hi.mono h)
  · simpa using ge_of_tendsto (hn.continuousWithinAt (s := Set.Ioi 0) (x := 0)) (hi.mono hb)

theorem signed (E : Duo L) {X : Fin 3 → ℝ} {w : Fin 6 → ℝ} (hw : L.Tangent X six 1 w)
    (h3 : w 3 = 0) (h4 : w 4 = 0) (h5 : w 5 = 0)
    {x y : ℝ} (hx : x = X 1-X 0) (hy : y = X 2-X 0) :
    0 ≤ x*(E.scale x*w 1)+y*(E.scale y*w 2) ∧
    0 ≤ x*E.rel x*(E.scale x*w 1)+y*E.rel y*(E.scale y*w 2) := by
  let U := x*(E.scale x*w 1)+y*(E.scale y*w 2)
  let V := x*E.rel x*(E.scale x*w 1)+y*E.rel y*(E.scale y*w 2)
  have hp (a : ℝ) : 0 ≤ E.A*E.p*U + exp ((E.q-E.p)*a)*(E.B*E.q*V) := by
    let p := L.odds a
    let q := L.odds (a+x*1)
    let r := L.odds (a+y*1)
    let v : Fin 6 → ℝ := ![0,E.D a x,E.D a y,E.D a x*r+q*E.D a y,
       0*r+p*E.D a y,0*q+p*E.D a x]
    have hd (i : Fin 6) : HasDerivAt (fun t => g L x y a t i) (v i) 1 := by
      fin_cases i
      · exact hasDerivAt_const 1 (L.odds a)
      · exact E.diff a x
      · exact E.diff a y
      · exact (E.diff a x).mul (E.diff a y)
      · exact (hasDerivAt_const (1:ℝ) (L.odds a)).mul (E.diff a y)
      · exact (hasDerivAt_const (1:ℝ) (L.odds a)).mul (E.diff a x)
    have hs := hw.sign (g L x y a) v hd (by
      intro b u h
      have h' := h (a-X 0*b)
      rw [g_shift,← hx,← hy] at h'
      exact nonneg_of_mul_nonneg_right h' (L.empty_pos _ _ _))
    simp only [pairing_six,h3,h4,h5,zero_mul,add_zero] at hs
    change 0 ≤ w 0*0 + (w 1*E.D a x + w 2*E.D a y) at hs
    have he : exp (E.q*a) = exp (E.p*a) * exp ((E.q-E.p)*a) := by
      rw [← exp_add]; congr 1; ring
    apply nonneg_of_mul_nonneg_right _ (exp_pos (E.p*a))
    unfold D at hs
    rw [he] at hs
    dsimp only [U,V]
    linarith only [hs]
  have h (t : ℝ) (ht : 0 < t) : 0 ≤ E.A*E.p*U + t*(E.B*E.q*V) := by
    have hf := hp (log t / (E.q-E.p))
    rw [mul_div_cancel₀ _ (sub_pos.mpr E.hq).ne',exp_log ht] at hf
    exact hf
  obtain ⟨hu,hv⟩ := linear_limit h
  exact ⟨nonneg_of_mul_nonneg_right hu (mul_pos E.ha E.hp),
    nonneg_of_mul_nonneg_right hv (mul_pos E.hb (E.hp.trans E.hq))⟩

theorem single_zero {x y s t a u v : ℝ} (hx : 0 < x) (hy : x < y)
    (es : s = E.rel x) (et : t = E.rel y)
    (h1 : a+u+v = 0) (h2 : a+s*u+t*v = 0)
    (lo : 0 ≤ x*u+y*v) (hi : 0 ≤ x*s*u+y*t*v) : a = 0 ∧ u = 0 ∧ v = 0 := by
  have hd := sub_pos.mpr E.hq
  have hh := mul_pos hd hx
  have hi' := mul_lt_mul_of_pos_left hy hd
  unfold rel at es et
  have ht : 1 < t := by rw [et]; exact one_lt_exp_iff.mpr (hh.trans hi')
  obtain ⟨hp,hn⟩ := curvature hh hi'
  rw [← es,← et] at hp hn
  have ha : (s-1)*u + (t-1)*v = 0 := by linarith
  have hu : 0 ≤ u := by
    apply nonneg_of_mul_nonneg_left _ hp
    have he := mul_nonneg (mul_pos hd (sub_pos.mpr ht)).le lo
    linarith only [he, congrArg (fun z => (E.q-E.p)*y*z) ha]
  have hv : u ≤ 0 := by
    by_contra! h
    have he := mul_nonneg (mul_pos hd (sub_pos.mpr ht)).le hi
    linarith only [he, mul_neg_of_neg_of_pos hn h, congrArg (fun z => (E.q-E.p)*y*t*z) ha]
  have h0 := le_antisymm hv hu
  rw [h0,mul_zero,zero_add] at ha
  have hz := (mul_eq_zero.mp ha).resolve_left (sub_pos.mpr ht).ne'
  exact ⟨by linarith,h0,hz⟩
end Identification.Duo
