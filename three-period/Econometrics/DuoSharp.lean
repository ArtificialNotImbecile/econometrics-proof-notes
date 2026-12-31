import Econometrics.Orientation
import Econometrics.Resonance

noncomputable section
open Real
namespace Identification.Duo
open Quad Link
variable {L : Link} (E : Duo L)

theorem zero_g {X : Fin 3 → ℝ} (w : Fin 6 → ℝ)
    (h : ∀ a, pairing w (L.cell X 1 a ∘ six) = 0) :
    ∀ a, pairing w (g L (X 1-X 0) (X 2-X 0) a 1) = 0 := by
  intro a
  have he := h (a-X 0*1)
  rw [g_shift] at he
  exact (mul_eq_zero.mp he).resolve_left (L.empty_pos _ _ _).ne'

theorem distinct (hn : E.q ≠ 2*E.p) (X : Fin 3 → ℝ)
    (h01 : X 0 < X 1) (h12 : X 1 < X 2) : ¬ L.Identifies X := by
  intro hi
  obtain ⟨w,hw⟩ := tangent (six_mixed _ X) hi 1
  let x := X 1-X 0
  let y := X 2-X 0
  have hx : 0 < x := sub_pos.mpr h01
  have hy : x < y := sub_lt_sub_right h12 _
  have hd := sub_pos.mpr E.hq
  have he := E.eliminate hn x y w (zero_g w hw.vanish)
  have hs : 1 < E.rel x := one_lt_exp_iff.mpr (mul_pos hd hx)
  have ht : E.rel x < E.rel y := exp_lt_exp.mpr (mul_lt_mul_of_pos_left hy hd)
  have h := double_zero hs ht he
  have hU : E.scale x ≠ 0 := (exp_pos _).ne'
  have hV : E.scale y ≠ 0 := (exp_pos _).ne'
  simp only [mul_eq_zero,hU,hV,false_or] at h
  obtain ⟨h3,h4,h5⟩ := h
  obtain ⟨hL,hH⟩ := E.signed hw h3 h4 h5 (show x = _ from rfl) (show y = _ from rfl)
  have hz := E.single_zero hx hy rfl rfl he.1 he.2.1 hL hH
  simp only [mul_eq_zero,hU,hV,false_or] at hz
  obtain ⟨a,b,c⟩ := hz
  have h0 : w = 0 := by ext i; fin_cases i <;> simp [a,b,c,h3,h4,h5]
  have hu := hw.unit
  simp [h0] at hu

theorem repeated (hn : E.q ≠ 2*E.p) (X : Fin 3 → ℝ)
    (he : X 0 = X 1) : ¬ L.Identifies X := by
  by_cases hc : X 2 = X 0
  · exact L.constant_fails X (X 0) (by intro i; fin_cases i <;> simp [he,hc])
  intro hi
  obtain ⟨w,hw⟩ := tangent (four_mixed _ he) hi 1
  let v : Fin 6 → ℝ := ![w 0,0,w 1,w 2,0,w 3]
  have hv (a : ℝ) : pairing v (L.cell X 1 a ∘ six) = 0 := by
    convert hw.vanish a using 1
    rw [pairing_six]
    have h4 (z : Fin 4 → ℝ) : pairing w z =
        w 0*z 0+(w 1*z 1+(w 2*z 2+w 3*z 3)) := by
      simp only [pairing,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
      rfl
    rw [h4]
    change w 0*_ + (0*_ + (w 1*_ + (w 2*_ + (0*_ + w 3*_)))) = _
    simp only [zero_mul,zero_add]; rfl
  have hq := E.eliminate hn _ _ v (zero_g v hv)
  let V := E.scale (X 2-X 0)
  let t := E.rel (X 2-X 0)
  have ht : t ≠ 1 := fun e => mul_ne_zero (sub_pos.mpr E.hq).ne' (sub_ne_zero.mpr hc)
      (exp_injective (e.trans exp_zero.symm))
  have hV : V ≠ 0 := (exp_pos _).ne'
  rw [← he,sub_self,show E.rel 0 = 1 by simp [rel],show E.scale 0 = 1 by simp [scale]] at hq
  change relations 1 t (w 0) (1*0) (V*w 1) (1*V*w 2) (V*0) (1*w 3) at hq
  simp only [relations,one_mul,mul_zero,add_zero] at hq
  obtain ⟨h1,h2,h3,_,h5⟩ := hq
  have b : w 1 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (sub_ne_zero.mpr ht) hV)
    linear_combination h2 - h1
  have c : w 2 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (sub_ne_zero.mpr ht) hV)
    linear_combination h5 - h3
  simp [b,c] at h1 h3
  have h0 : w = 0 := by ext i; fin_cases i <;> simp [h1,b,c,h3]
  have hu := hw.unit
  simp [h0] at hu

theorem lower (hn : E.q ≠ 2*E.p) : ¬ L.Possible 3 := by
  rintro ⟨X,hi⟩
  let Z := X ∘ Tuple.sort X
  have hZ : L.Identifies Z := permute hi (Tuple.sort X)
  have hm : Monotone Z := Tuple.monotone_sort X
  rcases (hm (show (0 : Fin 3) ≤ 1 by decide)).eq_or_lt with h | h
  · exact E.repeated hn Z h hZ
  rcases (hm (show (1 : Fin 3) ≤ 2 by decide)).eq_or_lt with e | e
  · let p : Equiv.Perm (Fin 3) := Equiv.swap 0 2
    exact E.repeated hn (Z ∘ p) (show Z 2 = Z 1 from e.symm) (permute hZ p)
  · exact E.distinct hn Z h e hZ

theorem minimum_four (hn : E.q ≠ 2*E.p) : L.Minimum 4 :=
  sharp (E.lower hn) ⟨_,E.upper⟩

theorem exact_minimum (E : Duo L) : L.Minimum (if E.q = 2*E.p then 3 else 4) := by
  split_ifs with h
  · exact E.minimum_three h
  · exact E.minimum_four h

theorem three_iff (E : Duo L) : L.Possible 3 ↔ E.q = 2*E.p := by
  exact ⟨fun h => Classical.byContradiction fun hn => E.lower hn h,fun h => (E.minimum_three h).1⟩

end Identification.Duo
