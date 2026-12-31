import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic

/-! Two smooth increasing convex factors for the odds ratio at a removable singularity. -/
noncomputable section
open Real Filter Topology Set
namespace Identification.Tail

def E := dslope exp 0
def B (x : ℝ) := (E (-x))⁻¹
theorem E_zero : E 0 = 1 := by simp [E,dslope_same]
theorem E_eq {x : ℝ} (hx : x ≠ 0) : E x = (exp x-1)/x := by
  rw [E,dslope_of_ne _ hx,slope_def_field,sub_zero,exp_zero]

theorem E_pos (x : ℝ) : 0 < E x := by
  rcases lt_trichotomy x 0 with h|e|h
  · rw [E_eq h.ne]
    exact div_pos_of_neg_of_neg (sub_neg.mpr (exp_lt_one_iff.mpr h)) h
  · simp [e,E_zero]
  · rw [E_eq h.ne']
    exact div_pos (sub_pos.mpr (one_lt_exp_iff.mpr h)) h

theorem B_pos (x : ℝ) : 0 < B x := inv_pos.mpr (E_pos _)

theorem B_eq {x : ℝ} (hx : x ≠ 0) : B x = x*exp x/(exp x-1) := by
  have hn : exp x - 1 ≠ 0 := sub_ne_zero.mpr (fun e => hx (exp_injective (e.trans exp_zero.symm)))
  rw [B,E_eq (neg_ne_zero.mpr hx),inv_div,exp_neg]
  have hm := neg_ne_zero.mpr hn
  rw [neg_sub] at hm
  field_simp [hm]
  ring

theorem E_smooth : ContDiff ℝ 3 E := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases e : x = 0
  · subst x
    have he : AnalyticAt ℝ exp 0 := by rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.exp_analytic _
    obtain ⟨p,hp⟩ := he
    have h : AnalyticAt ℝ E 0 := ⟨_,hp.has_fpower_series_dslope_fslope⟩
    exact h.contDiffAt
  have h : E =ᶠ[𝓝 x] fun t => (exp t-1)/t := (eventually_ne_nhds e).mono fun _ ht => E_eq ht
  exact ((contDiffAt_id.exp.sub contDiffAt_const).div contDiffAt_id e).congr_of_eventuallyEq h

theorem B_smooth : ContDiff ℝ 3 B :=
  (E_smooth.comp contDiff_id.neg).inv fun _ => (E_pos _).ne'

theorem off_positive {f : ℝ → ℝ} (hf : Continuous f) (h : ∀ x : ℝ, x ≠ 0 → 0 ≤ f x) :
    ∀ x, 0 ≤ f x := by
  intro x
  by_cases e : x = 0
  · subst x
    exact ge_of_tendsto (hf.continuousWithinAt (s := {0}ᶜ) (x := 0)).tendsto
      (eventually_mem_nhdsWithin.mono fun t ht => h t ht)
  · exact h x e

theorem curvature {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f)
    (h₁ : ∀ x : ℝ, x ≠ 0 → 0 ≤ deriv f x)
    (h₂ : ∀ x : ℝ, x ≠ 0 → 0 ≤ deriv (deriv f) x) :
    Monotone f ∧ ConvexOn ℝ univ f := by
  have hf' : ContDiff ℝ 2 (deriv f) := ((contDiff_succ_iff_deriv (n := 2)).mp hf).2
  have hf'' : ContDiff ℝ 1 (deriv (deriv f)) := ((contDiff_succ_iff_deriv (n := 1)).mp hf').2
  have hd := hf.differentiable (by norm_num)
  exact ⟨monotone_of_deriv_nonneg hd (off_positive hf'.continuous h₁),
    convexOn_of_deriv2_nonneg convex_univ hf.continuous.continuousOn hd.differentiableOn
      (hf'.differentiable (by norm_num)).differentiableOn
      (fun x _ => off_positive hf''.continuous h₂ x)⟩

theorem E_first {x : ℝ} (h : x ≠ 0) : deriv E x = (exp x*x-(exp x-1))/x^2 := by
  have hx := (((hasDerivAt_exp x).sub_const 1).div (hasDerivAt_id' x) h)
  simpa only [one_mul,mul_one] using
    (hx.congr_of_eventuallyEq (f₁ := E) ((eventually_ne_nhds h).mono fun _ e => E_eq e)).deriv

theorem E_second {x : ℝ} (h : x ≠ 0) :
    deriv (deriv E) x = (((x-2)*x+2)*exp x-2)/x^3 := by
  have hx := ((((hasDerivAt_exp x).mul (hasDerivAt_id' x)).sub
    ((hasDerivAt_exp x).sub_const 1)).div ((hasDerivAt_id' x).pow 2) (pow_ne_zero 2 h))
  have hh : deriv E =ᶠ[𝓝 x] fun t => (exp t*t-(exp t-1))/t^2 :=
    (eventually_ne_nhds h).mono fun _ e => E_first e
  rw [(hx.congr_of_eventuallyEq hh).deriv]
  norm_num
  field_simp
  ring

theorem E_convex : Monotone E ∧ ConvexOn ℝ univ E := by
  refine curvature E_smooth ?_ ?_
  · intro x h
    rw [E_first h]
    apply div_nonneg _ (sq_nonneg _)
    have hn := mul_le_mul_of_nonneg_left (add_one_le_exp (-x)) (exp_pos x).le
    rw [← exp_add,add_neg_self,exp_zero] at hn
    linarith
  · intro x h
    let f := fun x : ℝ => ((x-2)*x+2)*exp x-2
    have hd (t : ℝ) : HasDerivAt f (t^2*exp t) t := by
      have hi := hasDerivAt_id' t
      convert (((((hi.sub_const 2).mul hi).add_const 2).mul (hasDerivAt_exp t)).sub_const 2) using 1
      ring
    have hm : Monotone f := monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt)
      (fun t => by rw [(hd t).deriv]; positivity)
    have hz : f 0 = 0 := by norm_num [f]
    rw [E_second h]
    rcases lt_or_gt_of_ne h with he|he
    · exact div_nonneg_of_nonpos (show f x ≤ 0 by exact (hm he.le).trans hz.le)
        (by rw [pow_succ]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) he.le)
    · exact div_nonneg (hz.ge.trans (hm he.le)) (by positivity)
end Identification.Tail
