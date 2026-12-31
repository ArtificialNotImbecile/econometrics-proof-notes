import Econometrics.Align

noncomputable section
open Real Set Topology Filter
namespace Identification.Tail
open Link Quad Duo
variable {L : Link} {X : Fin 3 → ℝ} {p q A H x y s : ℝ} {w : Fin 6 → ℝ}

theorem pole_contradiction {c d : ℝ} (T : Ends L p p A H) (hl : ¬L.Logistic)
    (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : ∀ t, c*(R L p t-A) = d*exp (p*t)*(R L p t-H)) : c=0 ∧ d=0 := by
  rcases hd.eq_or_lt with e|hd'
  · refine ⟨?_,e.symm⟩
    exact (constant_R (a := -c*A) (b := c) T.hp hl fun t => by
      have h := he t; rw [← e] at h; linarith).2
  rcases hc.eq_or_lt with e|hc'
  · exfalso
    have k := constant_R (a := -H) (b := 1) T.hp hl fun t => by
      have h := he t
      rw [← e,zero_mul] at h
      have := (mul_eq_zero.mp h.symm).resolve_left (mul_pos hd' (exp_pos _)).ne'
      linarith
    exact one_ne_zero k.2
  let z := log (c/d)/p
  have hz : d*exp (p*z) = c := by
    rw [show p*z=log (c/d) from mul_div_cancel₀ _ T.hp.ne',exp_log (div_pos hc' hd'),
      mul_div_cancel₀ _ hd'.ne']
  have h := he z
  rw [hz] at h
  have e : A = H := by linarith [mul_left_cancel₀ hc'.ne' h]
  have ha : ∀ t, R L p t = A := by
    apply fill_point (f := R L p) ((cont_odds L).div (by fun_prop) (fun _ => (exp_pos _).ne'))
      continuous_const z
    intro t ht
    have hn : c-d*exp (p*t) ≠ 0 := by
      rw [← hz]
      exact sub_ne_zero.mpr fun k => ht (mul_left_cancel₀ T.hp.ne' (exp_injective
        (mul_left_cancel₀ hd'.ne' k.symm)))
    have k := he t
    rw [← e] at k
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ hn
    linear_combination k
  exact (one_ne_zero (constant_R (a := -A) (b := 1) T.hp hl
    (fun t => by rw [ha]; ring)).2).elim

theorem equal_repeat (T : Ends L p p A H) (he : X 0 = X 1) (hi : L.Identifies X) :
    L.Logistic := by
  by_contra hl
  choose w hw using fun n : ℕ => duplicate_frame T he hi (-(n:ℝ))
  obtain ⟨v,hu,φ,hφ,hv⟩ := subseq w (fun n => (hw n).1)
  have h1 := lim_zero (hv 1) (fun n => (hw (φ n)).2.1)
  have h4 := lim_zero (hv 4) (fun n => (hw (φ n)).2.2.1)
  have es : system L p 0 1 (w ∘ φ) (fun n => (φ n:ℝ)) := by
    intro n t
    simpa using (hw (φ n)).2.2.2 t
  obtain ⟨h0,h2⟩ := move_down T hl le_rfl one_pos hφ hv es
  simp only [h1,add_zero,mul_eq_zero,T.ha.ne',or_false] at h0
  have k := constant_R (a := v 3*H) (b := v 5) T.hp hl (fun t => by
    have e : aligned v (R L p t) (R L p t) H 1 (exp (p*t)) = 0 := by
      apply aligned_limit (v := w ∘ φ) hv tendsto_const_nhds tendsto_const_nhds
        ((show Tendsto (R L p) atTop (𝓝 H) from T.hi).comp (up hφ one_pos t))
        tendsto_const_nhds tendsto_const_nhds
      intro n
      have a := (align (es n t)).1
      rw [zero_mul,add_zero] at a
      exact a
    rw [aligned,h0,h1,h2,h4] at e
    apply mul_left_cancel₀ (mul_pos (exp_pos (p*t)) (R_pos L p t)).ne'
    linear_combination e)
  have h3 := (mul_eq_zero.mp k.1).resolve_right T.hh.ne'
  have ev : v = 0 := by ext i; fin_cases i <;> simp [h0,h1,h2,h3,h4,k.2]
  simp [ev] at hu

theorem equal_distinct (T : Ends L p p A H) (hi : L.Identifies X)
    (hl : X 0 < X 1) (hr : X 1 < X 2) : L.Logistic := by
  by_contra hn
  let x := X 0-X 1
  let y := X 2-X 1
  have hx : x < 0 := sub_neg.mpr hl
  have hy : 0 < y := sub_pos.mpr hr
  choose w hw using fun n : ℕ => frame T (show x = _ from rfl) (show y = _ from rfl) hi (n:ℝ)
  obtain ⟨v,hu,φ,hφ,hv⟩ := subseq w (fun n => (hw n).unit)
  have es : system L p x y (w ∘ φ) (fun n => (φ n:ℝ)) := fun n => (hw (φ n)).eqn
  obtain ⟨h01,h2⟩ := move_down T hn hx.le hy hφ hv es
  have h0 := (mul_eq_zero.mp h01).resolve_right T.ha.ne'
  obtain ⟨h3,h45⟩ := move_up T hn hx hy hφ hv es
  have hl' := ge_of_tendsto (((hv 0).const_mul x).add ((hv 2).const_mul y))
    (eventually_of_forall fun n => by
      simpa [J,U,div_self (exp_pos _).ne'] using (hw (φ n)).left)
  have hr' := ge_of_tendsto ((((hv 4).add (hv 5)).const_mul x).sub ((hv 5).const_mul y))
    (eventually_of_forall fun n => (hw (φ n)).right)
  rw [h2,mul_zero,add_zero] at hl'
  rw [h45,mul_zero] at hr'
  have hc : 0 ≤ v 1 := by
    by_contra! e
    exact (mul_neg_of_neg_of_pos hx (show 0 < v 0 by linarith)).not_le hl'
  have hd : 0 ≤ v 4 := by
    by_contra! e
    linarith only [hr',mul_pos hy (show 0 < v 5 by linarith)]
  have k := pole_contradiction T hn hc (mul_nonneg hd T.ha.le) (fun t => by
    have e : aligned v A (R L p t) H 1 (exp (p*t)) = 0 :=
      aligned_limit (v := w ∘ φ) hv ((show Tendsto (R L p) atBot (𝓝 A) from T.lo).comp
        (down hφ hx t)) tendsto_const_nhds ((show Tendsto (R L p) atTop (𝓝 H) from T.hi).comp
        (up hφ hy t)) tendsto_const_nhds tendsto_const_nhds (fun n => (align (es n t)).1)
    rw [aligned,h2,h3,show v 0 = -v 1 by linarith,show v 5 = -v 4 by linarith] at e
    linear_combination e)
  have h4 := (mul_eq_zero.mp k.2).resolve_right T.ha.ne'
  have ev : v = 0 := by ext i; fin_cases i <;> simp <;> linarith [k.1]
  simp [ev] at hu

theorem equal_logistic (T : Ends L p p A H) (hi : L.Identifies X) : L.Logistic := by
  let Z := X ∘ Tuple.sort X
  have hZ : L.Identifies Z := permute hi (Tuple.sort X)
  have hm : Monotone Z := Tuple.monotone_sort X
  rcases (hm (show (0 : Fin 3) ≤ 1 by decide)).eq_or_lt with h|h
  · exact equal_repeat T h hZ
  rcases (hm (show (1 : Fin 3) ≤ 2 by decide)).eq_or_lt with e|e
  · let revP : Equiv.Perm (Fin 3) := Equiv.swap 0 2
    exact equal_repeat T (show Z 2 = Z 1 from e.symm) (permute hZ revP)
  exact equal_distinct T hZ h e

end Identification.Tail
