import Econometrics.FastRoots
import Econometrics.Recover
import Econometrics.RepeatSite

noncomputable section
open Real Set Topology Filter
namespace Identification.Tail
open Link Quad Duo
variable {L : Link} {X : Fin 3 → ℝ} {p q A H x y s : ℝ} {w : Fin 6 → ℝ}

namespace Bridge
variable (B : Bridge L p q A H)
theorem at_pole (T : Ends L p q A H) (hu : 0 < B.u) (hd : 0 < B.d) :
    ∃ t, B.u = B.d*(A*exp (p*t)) ∧ B.u*(A*exp (p*t)) = (B.u+B.v)*(H*exp (q*t)) := by
  let t := log (B.u/(B.d*A))/p
  have ht : exp (p*t) = B.u/(B.d*A) := by
    rw [show p*t = log (B.u/(B.d*A)) from mul_div_cancel₀ _ T.hp.ne',
      exp_log (div_pos hu (mul_pos hd T.ha))]
  have e : B.u = B.d*(A*exp (p*t)) := by
    rw [ht,← mul_assoc,mul_div_cancel₀ _ (mul_pos hd T.ha).ne']
  have h := B.eqn t
  rw [sub_eq_zero.mpr e,zero_mul] at h
  exact ⟨t,e,sub_eq_zero.mp h.symm⟩

theorem double (T : Ends L p q A H) (hu : 0 < B.u) (hd : 0 < B.d) (hq : q = 2*p) :
    Nonempty (Shape L p q) := by
  obtain ⟨t,he,hf⟩ := B.at_pole T hu hd
  subst q
  have hk : B.d*A^2 = (B.u+B.v)*H := by
    nth_rw 1 [he] at hf
    rw [show 2*p*t=p*t+p*t by ring,exp_add] at hf
    apply mul_right_cancel₀ (sq_pos_of_pos (exp_pos (p*t))).ne'
    linear_combination hf
  apply two_modes T.hp rfl T.ha T.hh
  refine fill_point (cont_odds L) (by fun_prop) t ?_
  intro z hz
  have hn : B.u-B.d*(A*exp (p*z)) ≠ 0 := by
    rw [he]
    exact sub_ne_zero.mpr fun e => hz (mul_left_cancel₀ T.hp.ne' (exp_injective
      (mul_left_cancel₀ T.ha.ne' (mul_left_cancel₀ hd.ne' e.symm))))
  apply mul_left_cancel₀ hn
  have h := B.eqn z
  rw [show 2*p*z=p*z+p*z by ring,exp_add] at h ⊢
  linear_combination h + exp (p*z)^2*hk

theorem pure (T : Ends L p q A H) (hu : 0 < B.u) (hd : 0 < B.d) (hv : B.v = 0) :
    Nonempty (Shape L p q) := by
  obtain ⟨t,he,hf⟩ := B.at_pole T hu hd
  rw [hv,add_zero] at hf
  have hc := mul_left_cancel₀ hu.ne' hf
  apply recover (t := t) T.hp T.hq (mul_pos T.ha (exp_pos (p*t)))
  intro z
  have h := B.eqn z
  have a : A*exp (p*z) = A*exp (p*t)*exp (p*(z-t)) := by
    rw [mul_sub,exp_sub]; field_simp; ring
  have b : H*exp (q*z) = A*exp (p*t)*exp (q*(z-t)) := by
    rw [hc,mul_sub,exp_sub]; field_simp; ring
  rw [a,b,hv,← mul_assoc B.d,← he] at h
  apply mul_left_cancel₀ hu.ne'
  linear_combination h

theorem classify (T : Ends L p q A H) (hpq : p < q) (hi : L.Identifies X)
    (hl : X 0 < X 1) (hr : X 1 < X 2) (B : Bridge L p q A H) :
    Nonempty (Shape L p q) := by
  rcases B.hd.eq_or_lt with e|hd
  · exact B.d_zero T hpq ⟨X,hi⟩ e.symm
  rcases B.hu.eq_or_lt with e|hu
  · exact B.u_zero T hpq ⟨X,hi⟩ e.symm hd
  by_cases hv : B.v = 0
  · exact B.pure T hu hd hv
  have hs : B.u+B.v ≠ 0 := by
    obtain ⟨t,_,h⟩ := B.at_pole T hu hd
    intro e
    rw [e,zero_mul] at h
    exact (mul_pos hu (mul_pos T.ha (exp_pos _))).ne' h
  rcases lt_trichotomy q (2*p) with e|e|e
  · exact (hs (B.extra (B.slow_extra T e hu hv))).elim
  · exact B.double T hu hd e
  · obtain ⟨w,h⟩ := tangent (six_mixed _ X) hi 1
    have he := B.fast_exclude T e hd hs hv (sub_neg.mpr hl) (sub_pos.mpr hr) (recenter h.vanish)
    have := h.unit
    simp [he] at this
end Bridge

theorem increasing_rates (T : Ends L p q A H) (hpq : p < q) :
    L.Identifies X ↔ Function.Injective X ∧ Nonempty (Shape L p q) := by
  refine ⟨fun hi => ?_,fun ⟨hx,⟨S⟩⟩ => S.all_sites hx⟩
  let σ := Tuple.sort X
  let Z := X ∘ σ
  have hZ : L.Identifies Z := permute hi σ
  have hm : Monotone Z := Tuple.monotone_sort X
  rcases (hm (show (0 : Fin 3) ≤ 1 by decide)).eq_or_lt with h|h
  · exact (repeat_fails T hpq h hZ).elim
  rcases (hm (show (1 : Fin 3) ≤ 2 by decide)).eq_or_lt with e|e
  · let revP : Equiv.Perm (Fin 3) := Equiv.swap 0 2
    exact (repeat_fails T hpq (show Z 2 = Z 1 from e.symm) (permute hZ revP)).elim
  obtain ⟨B⟩ := bridge T hpq hZ h e
  refine ⟨?_,B.classify T hpq hZ h e⟩
  have hiZ : Function.Injective Z := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  intro i j hij
  obtain ⟨a,rfl⟩ := σ.surjective i
  obtain ⟨b,rfl⟩ := σ.surjective j
  have he : a = b := hiZ hij
  exact congrArg σ he

end Identification.Tail
