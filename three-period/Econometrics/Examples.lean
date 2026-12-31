import Econometrics.Classification

noncomputable section
open Real Set Topology Filter
namespace Identification.Tail
open Link Quad Duo
variable {L : Link} {X : Fin 3 → ℝ} {p q A H x y s : ℝ} {w : Fin 6 → ℝ}

theorem secant_strict : StrictMono E := by
  have hl (x : ℝ) : exp x = 1+E x*x := by
    by_cases h : x=0
    · simp [h]
    rw [E_eq h,div_mul_cancel₀ _ h]; ring
  intro a b h
  apply lt_of_le_of_ne (E_convex.1 h.le)
  intro e
  have he := strictConvexOn_exp.2 (mem_univ a) (mem_univ b) h.ne
    (show (0:ℝ)<1/2 by norm_num) (show (0:ℝ)<1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at he
  have hm : E (1/2*a+1/2*b) = E b := le_antisymm (E_convex.1 (by linarith))
    (e ▸ E_convex.1 (show a ≤ 1/2*a+1/2*b by linarith))
  rw [hl a,hl b,hl (1/2*a+1/2*b),hm,e] at he
  linarith

theorem ratio_strict (hp : 0 < p) (hq : 0 < q) : StrictMono (ratio p q) := by
  intro x y he
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
    (secant_strict (mul_lt_mul_of_pos_left he hq)) (div_pos hq hp)) (B_pos (p*x)) |>.trans_le
      (mul_le_mul_of_nonneg_left (B_convex.1 (mul_le_mul_of_nonneg_left he.le hp.le))
        (mul_pos (div_pos hq hp) (E_pos _)).le)

theorem ratio_left (hp : 0 < p) (hq : 0 < q) :
    Tendsto (fun z => ratio p q z/exp (p*z)) atBot (𝓝 1) := by
  have h := ((left_small hq).sub_const 1).div ((left_small hp).sub_const 1) (by norm_num)
  norm_num at h
  apply h.congr'
  filter_upwards [eventually_lt_atBot (0:ℝ)] with z hz
  simp only [Pi.div_apply,ratio_eq hp hq hz.ne,exp_neg]
  have hn := ex_ne (mul_ne_zero hp.ne' hz.ne)
  field_simp
  ring

theorem ratio_right (hp : 0 < p) (hq : 0 < q) :
    Tendsto (fun z => ratio p q z/exp (q*z)) atTop (𝓝 1) := by
  simpa only [Function.comp_def,inv_div,← reciprocal,neg_neg,mul_neg,exp_neg,inv_inv,
    inv_div_inv,inv_one] using
    ((ratio_left hq hp).comp tendsto_neg_atTop_atBot).inv₀ one_ne_zero

theorem realization (hp : 0 < p) (hq : 0 < q) {C : ℝ} (hc : 0 < C) (s : ℝ) :
    ∃ L : Link, (∀ z, L.odds z = C*ratio p q (z-s)) ∧ Ends L p q
      (C*exp (p*(-s))) (C*exp (q*(-s))) := by
  let g := fun z => C*ratio p q (z-s)
  have gh (z) : 0 < g z := mul_pos hc (ratio_pos hp hq _)
  have gc : Continuous g := continuous_const.mul ((ratio_cont p q).comp
    (continuous_id.sub continuous_const))
  have gm : StrictMono g := fun _ _ h => mul_lt_mul_of_pos_left
    (ratio_strict hp hq (sub_lt_sub_right h s)) hc
  have l : Tendsto (fun z => g z/exp (p*z)) atBot (𝓝 (C*exp (p*(-s)))) := by
    simpa only [g,sub_eq_add_neg,one_mul,mul_div_assoc] using
      (at_neg (ratio_left hp hq) (-s)).const_mul C
  have r : Tendsto (fun z => g z/exp (q*z)) atTop (𝓝 (C*exp (q*(-s)))) := by
    simpa only [g,sub_eq_add_neg,one_mul,mul_div_assoc] using
      (at_pos (ratio_right hp hq) (-s)).const_mul C
  have gl : Tendsto g atBot (𝓝 0) := by
    simpa only [div_mul_cancel₀ _ (exp_pos _).ne',mul_zero] using l.mul (left_small hp)
  have gr : Tendsto (fun z => (g z)⁻¹) atTop (𝓝 0) := by
    have k := (r.inv₀ (mul_pos hc (exp_pos _)).ne').mul (small_exp (neg_lt_zero.mpr hq))
    simp only [mul_zero] at k
    apply k.congr'
    refine eventually_of_forall fun z => ?_
    simp only [inv_div,neg_mul,exp_neg]
    field_simp [(gh z).ne']
    exact mul_comm _ _
  have gp (z) : 0 < 1+g z := add_pos one_pos (gh _)
  have left : Tendsto (fun z => g z/(1+g z)) atBot (𝓝 0) := by
    simpa using gl.div (gl.const_add 1) (by norm_num)
  have right : Tendsto (fun z => g z/(1+g z)) atTop (𝓝 1) := by
    have k := (gr.add_const 1).inv₀ (by norm_num)
    simp only [zero_add,inv_one] at k
    apply k.congr'
    refine eventually_of_forall fun z => ?_
    have := gh z
    field_simp
  have mono : StrictMono (fun z => g z/(1+g z)) := by
    intro x y h
    apply (div_lt_div_iff (gp x) (gp y)).mpr
    linarith [gm h]
  let M : Link := ⟨_,gc.div (continuous_const.add gc) (fun z => (gp z).ne'),
    fun z => div_pos (gh z) (gp z),fun z => (div_lt_one (gp z)).mpr (by linarith),mono,left,right⟩
  have he (z) : M.odds z = g z := by
    apply (div_eq_iff (sub_pos.mpr (M.hi z)).ne').mpr
    change g z/(1+g z) = g z*(1-g z/(1+g z))
    have := gp z
    field_simp
  exact ⟨M,he,hp,hq,mul_pos hc (exp_pos _),mul_pos hc (exp_pos _),
    by simp only [he]; exact l,by simp only [he]; exact r⟩

theorem sharp_family (hp : 0 < p) (hq : 0 < q) (hn : p ≠ q) {C : ℝ} (hc : 0 < C) (s : ℝ) :
    ∃ L : Link, (∀ z, L.odds z = C*ratio p q (z-s)) ∧ L.Minimum 3 ∧
      ∀ X : Fin 3 → ℝ, L.Identifies X ↔ Function.Injective X := by
  obtain ⟨M,h,T⟩ := realization hp hq hc s
  have S : Shape M p q := ⟨C,s,hp,hq,hc,h⟩
  exact ⟨M,h,three_minimum S T hn,fun X =>
    ⟨fun hX => ((identifies_iff_shape T hn).mp hX).1,fun hx => S.all_sites hx⟩⟩

end Identification.Tail
