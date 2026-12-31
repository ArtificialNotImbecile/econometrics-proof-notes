import Mathlib.Tactic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Elimination of the six mixed histories of a three-period quadratic
link. The intercept level is x and relative site multipliers are 1,s,t. -/
noncomputable section
open Real Filter
open scoped Topology
namespace Identification.Quad

/-- Cleared mixed histories divided by one power of the intercept. -/
def Q (h s t a u v b c d x : ℝ) : ℝ :=
    a * (1+h*x) * (1+s*x) * (1+t*x)
  + u * (1+x) * (1+h*s*x) * (1+t*x)
  + v * (1+x) * (1+s*x) * (1+h*t*x)
  + b * x * (1+x) * (1+h*s*x) * (1+h*t*x)
  + c * x * (1+h*x) * (1+s*x) * (1+h*t*x)
  + d * x * (1+h*x) * (1+h*s*x) * (1+t*x)

def rev (h s t a u v b c d x : ℝ) : ℝ :=
    a * x * (x+h) * (x+s) * (x+t)
  + u * x * (x+1) * (x+h*s) * (x+t)
  + v * x * (x+1) * (x+s) * (x+h*t)
  + b * (x+1) * (x+h*s) * (x+h*t)
  + c * (x+h) * (x+s) * (x+h*t)
  + d * (x+h) * (x+h*s) * (x+t)

theorem reverse_eq (h s t a u v b c d : ℝ) {x : ℝ} (hx : 0 < x) :
    rev h s t a u v b c d x = x^4 * Q h s t a u v b c d x⁻¹ := by
  unfold rev Q
  field_simp
  ring

theorem tails {h s t a u v b c d : ℝ} (hh : 0 < h) (hs : 0 < s) (ht : 0 < t)
    (he : ∀ x, 0 < x → 0 ≤ Q h s t a u v b c d x) :
    0 ≤ a+u+v ∧ 0 ≤ b+c+d := by
  have hf : Continuous (Q h s t a u v b c d) := by unfold Q; fun_prop
  have hg : Continuous (rev h s t a u v b c d) := by unfold rev; fun_prop
  have hv : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  have h1 := ge_of_tendsto (hf.continuousWithinAt (s := Set.Ioi 0) (x := 0))
    (hv.mono he)
  have h2 : 0 ≤ rev h s t a u v b c d 0 := by
    apply ge_of_tendsto (hg.continuousWithinAt (s := Set.Ioi 0) (x := 0))
    filter_upwards [hv] with x hx
    rw [reverse_eq _ _ _ _ _ _ _ _ _ hx]
    exact mul_nonneg (by positivity) (he _ (inv_pos.mpr hx))
  constructor
  · simpa [Q] using h1
  · apply nonneg_of_mul_nonneg_left _ (show 0 < h^2*s*t by positivity)
    unfold rev at h2
    linarith only [h2]

def A (s t u v : ℝ) := (s-1)*u + (t-1)*v
def B (s t c d : ℝ) := (s-1)*t*c + (t-1)*s*d
def C (s t u v c d : ℝ) := (s-1)*t*u + (t-1)*s*v - A s t c d

theorem relation {h s t a u v b c d : ℝ} (hh : 0 < h) (hne : h ≠ 1)
    (hs : 0 < s) (ht : 0 < t) (hz : ∀ x, 0 < x → Q h s t a u v b c d x = 0) :
    a+u+v = 0 ∧ b+c+d = 0 ∧ A s t u v = 0 ∧ B s t c d = 0 ∧ C s t u v c d = 0 := by
  have hp := tails hh hs ht (fun x hx => (hz x hx).ge)
  have hn := tails (a := -a) (u := -u) (v := -v) (b := -b) (c := -c) (d := -d)
    hh hs ht (fun x hx => by have := hz x hx; unfold Q at *; linarith only [this])
  have h1 : a+u+v = 0 := by linarith
  have h2 : b+c+d = 0 := by linarith
  refine ⟨h1,h2,?_⟩
  have pol (x : ℝ) (hx : 0 < x) :
      A s t u v + x*C s t u v c d - x^2*h*B s t c d = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (sub_ne_zero.mpr hne) hx.ne')
    have ee := hz x hx
    unfold C; unfold A B
    unfold Q at ee
    linear_combination ee - (1+h*x)*(1+s*x)*(1+t*x)*h1 -
      x*(1+x)*(1+h*s*x)*(1+h*t*x)*h2
  have p1 := pol 1 (by norm_num)
  have p2 := pol 2 (by norm_num)
  have p3 := pol 3 (by norm_num)
  refine ⟨?_,?_,?_⟩
  · linarith only [p1,p2,p3]
  · apply mul_left_cancel₀ hh.ne'
    linarith only [p1,p2,p3]
  · linarith only [p1,p2,p3]

/-- The two endpoint directional derivatives have opposite orientations. -/
theorem curvature {x y : ℝ} (hx : 0 < x) (hy : x < y) :
    0 < x * (exp y-1) - y * (exp x-1) ∧
    x * exp x * (exp y-1) - y * exp y * (exp x-1) < 0 := by
  have h := strictConvexOn_exp.slope_strict_mono_adjacent
    (Set.mem_univ _) (Set.mem_univ _) hx hy
  rw [exp_zero, sub_zero, div_lt_div_iff hx (sub_pos.mpr hy)] at h
  have h' := strictConvexOn_exp.slope_strict_mono_adjacent (Set.mem_univ _) (Set.mem_univ _)
    (neg_lt_neg hy) (neg_lt_zero.mpr hx)
  rw [exp_zero, div_lt_div_iff (by linarith) (by linarith), exp_neg, exp_neg] at h'
  field_simp at h'
  rw [div_lt_div_iff (by positivity) (by positivity)] at h'
  have hs : (exp y - exp x)*x < (exp x - 1)*(-x+y)*exp y := by
    apply lt_of_mul_lt_mul_left _ (exp_pos x).le
    linarith only [h']
  constructor
  · linarith only [h]
  · linarith only [hs]

theorem impossible {h s t a u v b c d x y : ℝ}
    (hh : 0 < h) (hne : h ≠ 1) (hx : 0 < x) (hy : x < y)
    (es : s = exp x) (et : t = exp y)
    (hz : ∀ z, 0 < z → Q h s t a u v b c d z = 0)
    (lo : 0 ≤ x*u + y*v) (hi : 0 ≤ (x+y)*b + y*c + x*d) :
    a = 0 ∧ u = 0 ∧ v = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have hs : 1 < s := by rw [es]; exact Real.one_lt_exp_iff.mpr hx
  have ht : s < t := by rw [es,et]; exact Real.exp_lt_exp.mpr hy
  obtain ⟨h1,h2,h3,h4,h5⟩ := relation hh hne (zero_lt_one.trans hs)
    (zero_lt_one.trans (hs.trans ht)) hz
  unfold C at h5
  unfold A at h3 h5
  unfold B at h4
  have hc : c = -s*u := by
    apply mul_left_cancel₀ (mul_ne_zero (sub_pos.mpr ht).ne' (sub_pos.mpr hs).ne')
    linear_combination h4 + s*h5 - s^2*h3
  have hd : d = -t*v := by
    apply mul_left_cancel₀ (mul_ne_zero (sub_pos.mpr ht).ne' (sub_pos.mpr (hs.trans ht)).ne')
    linear_combination -h4 - t*h5 + t^2*h3
  obtain ⟨hpos,hneg⟩ := curvature hx hy
  rw [← es,← et] at hpos hneg
  have ha : 0 ≤ u := by
    apply nonneg_of_mul_nonneg_left _ hpos
    have he := mul_nonneg (sub_pos.mpr (hs.trans ht)).le lo
    linarith only [he, congrArg (fun z => y*z) h3]
  have hb : u ≤ 0 := by
    have hi' : 0 ≤ x*s*u + y*t*v := by
      rw [hc,hd] at h2 hi
      linarith only [hi, congrArg (fun z => (x+y)*z) h2]
    by_contra! hu
    have he := mul_nonneg (sub_pos.mpr (hs.trans ht)).le hi'
    linarith only [he, mul_neg_of_neg_of_pos hneg hu, congrArg (fun z => y*t*z) h3]
  have hu := le_antisymm hb ha
  rw [hu,mul_zero,zero_add] at h3
  have hv := (mul_eq_zero.mp h3).resolve_left (sub_pos.mpr (hs.trans ht)).ne'
  simp_all only [hu,hv,mul_zero,add_zero,and_self]

end Identification.Quad
