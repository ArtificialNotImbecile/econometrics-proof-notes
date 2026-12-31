import Econometrics.Slow

noncomputable section
open Real Set Topology Filter
namespace Identification.Tail
open Link Quad Duo
variable {L : Link} {X : Fin 3 → ℝ} {p q A H x y s : ℝ} {w : Fin 6 → ℝ}

theorem cont_odds (L : Link) : Continuous L.odds :=
  L.cont.div (continuous_const.sub L.cont) (fun z => (sub_pos.mpr (L.hi z)).ne')

theorem fill_point {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (s : ℝ)
    (h : ∀ t, t ≠ s → f t = g t) (t : ℝ) : f t = g t := by
  by_cases e : t = s
  · subst t
    have he : f =ᶠ[𝓝[≠] s] g := eventually_mem_nhdsWithin.mono fun _ z => h _ z
    exact tendsto_nhds_unique ((hf.continuousAt.continuousWithinAt
      (s := {s}ᶜ)).tendsto.congr' he) hg.continuousAt.continuousWithinAt.tendsto
  exact h t e

theorem recover {C t : ℝ} (hp : 0 < p) (hq : 0 < q) (hc : 0 < C)
    (h : ∀ z, L.odds z*(1-exp (p*(z-t))) =
        C*exp (p*(z-t))*(1-exp (q*(z-t)))) : Nonempty (Shape L p q) := by
  refine ⟨⟨C,t,hp,hq,hc,fill_point (cont_odds L)
    (continuous_const.mul ((ratio_cont p q).comp (continuous_id.sub continuous_const))) t ?_⟩⟩
  intro z hz
  change L.odds z = C*ratio p q (z-t)
  rw [ratio_eq hp hq (sub_ne_zero.mpr hz),← mul_div_assoc]
  have he : 1-exp (-(p*(z-t))) ≠ 0 := by
    exact sub_ne_zero.mpr (Ne.symm fun e =>
      (neg_ne_zero.mpr (mul_ne_zero hp.ne' (sub_ne_zero.mpr hz))) (exp_injective (e.trans exp_zero.symm)))
  rw [eq_div_iff he,exp_neg]
  field_simp
  linear_combination -(h z)

theorem two_modes (hp : 0 < p) (hq : q = 2*p) (ha : 0 < A) (hh : 0 < H)
    (he : ∀ t, L.odds t = A*exp (p*t)+H*exp (q*t)) : Nonempty (Shape L p q) := by
  subst q
  let t := log (A/H)/p
  have ht : exp (p*t) = A/H := by rw [show p*t = log (A/H) from
    mul_div_cancel₀ _ hp.ne',exp_log (div_pos ha hh)]
  apply recover (t := t) hp (by positivity) (mul_pos ha (exp_pos (p*t)))
  intro z
  rw [he,show 2*p*z=p*z+p*z by ring,show 2*p*(z-t) = p*(z-t)+p*(z-t) by ring,
    exp_add,exp_add,mul_sub p z t,exp_sub,ht]
  field_simp
  ring

theorem from_duo (T : Ends L p q A H) (hpq : p < q) (h : L.Possible 3)
    (he : ∀ t, L.odds t = A*exp (p*t)+H*exp (q*t)) : Nonempty (Shape L p q) := by
  let D : Duo L := ⟨p,q,A,H,T.hp,hpq,T.ha,T.hh,he⟩
  exact two_modes T.hp (D.three_iff.mp h) T.ha T.hh he

namespace Bridge
variable (B : Bridge L p q A H)

theorem d_zero (T : Ends L p q A H) (hpq : p < q) (h : L.Possible 3) (hd : B.d = 0) :
    Nonempty (Shape L p q) := by
  have hx : Tendsto (fun t => A*exp (p*t)/exp (q*t)) atTop (𝓝 0) := by
    simpa only [sub_mul,exp_sub,← mul_div_assoc,mul_zero] using
      (small_exp (sub_neg.mpr hpq)).const_mul A
  have hk := ((T.hi.sub_const H).const_mul B.u).sub
    ((hx.const_mul B.u).sub_const ((B.u+B.v)*H))
  have hs : B.u+B.v = 0 := by
    apply mul_right_cancel₀ T.hh.ne'
    have he := lim_zero hk (fun t => by
      have e := B.eqn t
      rw [hd,zero_mul,sub_zero] at e
      field_simp
      linear_combination e)
    linear_combination he
  have hu : B.u ≠ 0 := fun e => B.nz ⟨e,by linarith,hd⟩
  apply from_duo T hpq h
  intro t
  apply mul_left_cancel₀ hu
  have e := B.eqn t
  rw [hd,hs] at e
  linear_combination e

theorem u_zero (T : Ends L p q A H) (hpq : p < q) (h : L.Possible 3)
    (hu : B.u = 0) (hd : 0 < B.d) : Nonempty (Shape L p q) := by
  have hy : Tendsto (fun t => H*exp (q*t)/exp (p*t)) atBot (𝓝 0) := by
    simpa only [sub_mul,exp_sub,← mul_div_assoc,mul_zero] using
      (left_small (sub_pos.mpr hpq)).const_mul H
  obtain ⟨t,ht⟩ := (tendsto_order.1 (T.lo.sub hy)).1 0 (by linarith [T.ha]) |>.exists
  have hg : 0 < L.odds t-H*exp (q*t) := by
    rw [← sub_div] at ht
    exact (div_pos_iff_of_pos_right (exp_pos _)).mp ht
  have hv : 0 < B.v := by
    have he := B.eqn t
    rw [hu] at he
    apply pos_of_mul_pos_left _ (mul_pos T.hh (exp_pos (q*t))).le
    linarith only [he,mul_pos (mul_pos hd (mul_pos T.ha (exp_pos (p*t)))) hg]
  have ha := T.ha
  have he (z) : L.odds z = (B.v*H/(B.d*A))*exp ((q-p)*z)+H*exp (q*z) := by
    have e := B.eqn z
    rw [hu] at e
    rw [sub_mul,exp_sub]
    field_simp
    linear_combination -e
  have hk := div_pos (mul_pos hv T.hh) (mul_pos hd T.ha)
  let D : Duo L := ⟨q-p,q,_,H,sub_pos.mpr hpq,sub_lt_self _ T.hp,hk,T.hh,he⟩
  have e : q = 2*(q-p) := D.three_iff.mp h
  have u : p = q-p := by linarith
  rw [u]
  exact two_modes (sub_pos.mpr hpq) e hk T.hh he
end Bridge

end Identification.Tail
