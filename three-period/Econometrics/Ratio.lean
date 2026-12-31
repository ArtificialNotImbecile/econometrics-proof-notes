import Econometrics.Secant
noncomputable section
open Real Filter Topology Set
namespace Identification.Tail
variable {x p q : ℝ}

theorem ex_ne (h : x ≠ 0) : exp x-1 ≠ 0 :=
  sub_ne_zero.mpr (fun e => h (exp_injective (e.trans exp_zero.symm)))

theorem B_first (h : x ≠ 0) : deriv B x = exp x*(exp x - 1 - x)/(exp x - 1)^2 := by
  have d := (((hasDerivAt_id' x).mul (hasDerivAt_exp x)).div
    ((hasDerivAt_exp x).sub_const 1) (ex_ne h))
  have he : B =ᶠ[𝓝 x] fun t => t*exp t/(exp t-1) :=
    (eventually_ne_nhds h).mono fun _ e => B_eq e
  rw [(d.congr_of_eventuallyEq he).deriv]
  ring

theorem B_second (h : x ≠ 0) :
    deriv (deriv B) x = exp x * ((x-2)*exp x+x+2)/(exp x-1)^3 := by
  have a := hasDerivAt_exp x
  have d := (a.mul ((a.sub_const 1).sub (hasDerivAt_id' x))).div
    ((a.sub_const 1).pow 2) (pow_ne_zero 2 (ex_ne h))
  have he : deriv B =ᶠ[𝓝 x] fun t => exp t*(exp t-1-t)/(exp t-1)^2 :=
    (eventually_ne_nhds h).mono fun _ e => B_first e
  rw [(d.congr_of_eventuallyEq he).deriv]
  norm_num
  field_simp [ex_ne h]
  ring

theorem B_convex : Monotone B ∧ ConvexOn ℝ univ B := by
  refine curvature B_smooth ?_ ?_
  · intro x h
    rw [B_first h]
    exact div_nonneg (mul_nonneg (exp_pos _).le (by linarith [add_one_le_exp x])) (sq_nonneg _)
  · intro x h
    let f := fun x : ℝ => (x-2)*exp x+x+2
    have hd (t : ℝ) : HasDerivAt f ((t-1)*exp t+1) t := by
      have hi := hasDerivAt_id' t
      convert ((((hi.sub_const 2).mul (hasDerivAt_exp t)).add hi).add_const 2) using 1
      ring
    have hm : Monotone f := by
      apply monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt)
      intro t
      rw [(hd t).deriv]
      have hn := mul_le_mul_of_nonneg_left (add_one_le_exp (-t)) (exp_pos t).le
      rw [← exp_add,add_neg_self,exp_zero] at hn
      linarith
    have hz : f 0 = 0 := by norm_num [f]
    rw [B_second h]
    rcases lt_or_gt_of_ne h with he|he
    · apply div_nonneg_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
        ((hm he.le).trans hz.le))
      rw [pow_succ]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr (exp_lt_one_iff.mpr he).le)
    · exact div_nonneg (mul_nonneg (exp_pos _).le (hz.ge.trans (hm he.le)))
        (pow_nonneg (sub_nonneg.mpr (one_lt_exp_iff.mpr he).le) _)

def ratio (p q z : ℝ) := (q/p)*E (q*z)*B (p*z)

theorem ratio_pos (hp : 0 < p) (hq : 0 < q) (z : ℝ) : 0 < ratio p q z :=
  mul_pos (mul_pos (div_pos hq hp) (E_pos _)) (B_pos _)

theorem ratio_eq (hp : 0 < p) (hq : 0 < q) (h : x ≠ 0) :
    ratio p q x = (exp (q*x)-1)/(1-exp (-(p*x))) := by
  have hn := ex_ne (neg_ne_zero.mpr (mul_ne_zero hp.ne' h))
  rw [ratio,E_eq (mul_ne_zero hq.ne' h),B,E_eq (neg_ne_zero.mpr (mul_ne_zero hp.ne' h)),inv_div]
  rw [show 1-exp (-(p*x)) = -(exp (-(p*x))-1) by ring]
  have hm := neg_ne_zero.mpr hn
  rw [neg_sub] at hm
  field_simp [hm]
  ring

theorem ratio_cont (p q : ℝ) : Continuous (ratio p q) :=
  (continuous_const.mul (E_smooth.continuous.comp (continuous_const.mul continuous_id))).mul
    (B_smooth.continuous.comp (continuous_const.mul continuous_id))

theorem reciprocal (p q : ℝ) (t : ℝ) :
    (ratio p q t)⁻¹ = ratio q p (-t) := by
  simp only [ratio,B,mul_neg,neg_neg,mul_inv,inv_inv,inv_div]
  ring

theorem flip (hp : 0 < p) (hq : 0 < q) (z : ℝ) :
    ratio p q z = exp ((p+q)*z) * ratio p q (-z) ∧
    1+ratio p q z = exp (q*z)*(1+ratio p q (-z)) := by
  by_cases hz : z = 0
  · simp [hz]
  have ha := ex_ne (mul_ne_zero hp.ne' hz)
  have hb := neg_ne_zero.mpr ha
  rw [neg_sub] at hb
  rw [ratio_eq hp hq hz,ratio_eq hp hq (neg_ne_zero.mpr hz),mul_neg,mul_neg,neg_neg,
    add_mul,exp_add,exp_neg,exp_neg]
  constructor <;> field_simp [hb] <;> ring

theorem affine_convex {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) (a b : ℝ) :
    ConvexOn ℝ univ (fun t => f (a+b*t)) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ u v hu hv h
  have k := hf.2 (mem_univ (a+b*x)) (mem_univ (a+b*y)) hu hv h
  simp only [smul_eq_mul] at k ⊢
  rwa [show a+b*(u*x+v*y) = u*(a+b*x)+v*(a+b*y) by linear_combination -a*h]

theorem ratio_convex (hp : 0 < p) (hq : 0 < q) :
    Monotone (ratio p q) ∧ ConvexOn ℝ univ (ratio p q) := by
  let f := fun x => E (q*x)
  let g := fun x => B (p*x)
  have hf : Monotone f := E_convex.1.comp (fun _ _ e => mul_le_mul_of_nonneg_left e hq.le)
  have hg : Monotone g := B_convex.1.comp (fun _ _ e => mul_le_mul_of_nonneg_left e hp.le)
  have h₁ : ConvexOn ℝ univ f := by simpa only [zero_add] using affine_convex E_convex.2 0 q
  have h₂ : ConvexOn ℝ univ g := by simpa only [zero_add] using affine_convex B_convex.2 0 p
  have h := h₁.mul h₂ (fun _ _ => (E_pos _).le) (fun _ _ => (B_pos _).le)
    ((hf.monovary hg).monovaryOn _)
  constructor
  · intro x y hxy
    unfold ratio
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hf hxy) (div_pos hq hp).le) (hg hxy)
      (B_pos _).le (mul_pos (div_pos hq hp) (E_pos _)).le
  · unfold ratio
    simpa only [Pi.smul_def,smul_eq_mul,Pi.mul_def,ratio,f,g,mul_assoc] using
      h.smul (div_pos hq hp).le
end Identification.Tail
