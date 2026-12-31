import Econometrics.Fast

noncomputable section
open Real Set Topology Filter
namespace Identification.Tail
open Link Quad Duo
variable {L : Link} {X : Fin 3 → ℝ} {p q A H x y s : ℝ} {w : Fin 6 → ℝ}

namespace Bridge
variable (B : Bridge L p q A H)

set_option maxHeartbeats 700000 in
theorem fast_exclude (T : Ends L p q A H) (hl : 2*p < q) (hd : 0 < B.d)
    (hs : B.u+B.v ≠ 0) (hv : B.v ≠ 0) (hx : x < 0) (hy : 0 < y)
    (h : van L x y 1 w) : w = 0 := by
  have hpq : p < q := by linarith [T.hp]
  have hc : B.c ≠ 0 := div_ne_zero (neg_ne_zero.mpr hs) (mul_pos (mul_pos hd T.ha) T.hh).ne'
  have hk : B.k ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hc hv)
    T.hh.ne')) (mul_pos (mul_pos hd T.ha) T.hh).ne'
  have hi (t) : test (swap w) (L.odds (t+x*1))⁻¹ (L.odds t)⁻¹ (L.odds (t+y*1))⁻¹ = 0 := by
    rw [swap_test _ (L.odds_pos _) (L.odds_pos _) (L.odds_pos _),h,zero_div]
  obtain ⟨a,b⟩ := edge_zero T h
  have b₁ : pairing (swap w) (edge x y (-q-p) 1) = 0 :=
    next_root (g := fun t => H⁻¹*exp (-q*t)) (at_pos T.inv)
      (small_exp (show 2*(-q)-(-q-p)<0 by linarith))
      (at_pos (f := fun t => (L.odds t)⁻¹-H⁻¹*exp (-q*t)) (B.inv_first T hpq hd))
      hc hi (lin_mode b H⁻¹)
  have b₂ : pairing (swap w) (edge x y (-q-2*p) 1) = 0 := by
    apply next_root (g := fun t => H⁻¹*exp (-q*t)+B.c*exp ((-q-p)*t)) (at_pos T.inv)
      (small_exp (show 2*(-q)-(-q-2*p)<0 by linarith))
      (at_pos (f := fun t => (L.odds t)⁻¹-(H⁻¹*exp (-q*t)+B.c*exp ((-q-p)*t)))
        (B.inv_second T hl hd)) hk hi
    intro t
    have e₁ := lin_mode b H⁻¹ t
    have e₂ := lin_mode b₁ B.c t
    simp only [lin] at e₁ e₂ ⊢
    linear_combination e₁ + e₂
  obtain ⟨h3,h4,h5⟩ : w 3 = 0 ∧ w 4 = 0 ∧ w 5 = 0 :=
    three_roots hx hy (by linarith [T.hp]) (by linarith [T.hp]) b₂ b₁ b
  have he (t) : lin w x y 1 L.odds t = 0 := by
    simpa only [lin,test_eq,h3,h4,h5,zero_mul,add_zero] using h t
  have a₁ : pairing w (edge x y q 1) = 0 := by
    apply lin_root T.hh.ne' (at_pos T.hi)
    simp only [he,zero_div]
    exact tendsto_const_nhds
  have a₂ : pairing w (edge x y (q-p) 1) = 0 := by
    apply lin_root (l := atTop) (f := fun t => L.odds t-H*exp (q*t))
      (div_ne_zero (mul_ne_zero hs T.hh.ne') (mul_pos hd T.ha).ne')
      (at_pos (f := fun t => L.odds t-H*exp (q*t)) (B.odds_second T hpq hd))
    apply (tendsto_const_nhds (x := (0:ℝ))).congr'
    refine eventually_of_forall fun t => ?_
    symm
    apply div_eq_zero_iff.mpr
    left
    have z := he t
    have e := lin_mode a₁ H t
    simp only [lin] at z e ⊢
    linear_combination z-e
  obtain ⟨h0,h1,h2⟩ := three_roots hx hy (by linarith) (by linarith [T.hp]) a a₂ a₁
  ext i
  fin_cases i <;> simp [h0,h1,h2,h3,h4,h5]
end Bridge

end Identification.Tail
