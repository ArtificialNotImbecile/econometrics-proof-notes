import Econometrics.Quadratic
/-! Impossibility for all three-site designs in the non-logistic quadratic family. -/
noncomputable section
open Real MeasureTheory Finset
namespace Identification.Quad
open Link
variable {h : ℝ}

@[simp] theorem six_last (a b c d e f : ℝ) : ![a,b,c,d,e,f] 5 = f := rfl

def low (x y r : ℝ) : Fin 6 → ℝ := ![1,exp (x*r),exp (y*r),0,0,0]
def high (x y r : ℝ) : Fin 6 → ℝ := ![0,0,0,exp ((x+y)*r),exp (y*r),exp (x*r)]
def lowD (x y : ℝ) : Fin 6 → ℝ := ![0,x*exp x,y*exp y,0,0,0]
def highD (x y : ℝ) : Fin 6 → ℝ := ![0,0,0,(x+y)*exp (x+y),y*exp y,x*exp x]

theorem exponential_deriv (x : ℝ) :
    HasDerivAt (fun r => exp (x*r)) (x*exp x) 1 := by
  simpa [mul_comm] using ((hasDerivAt_id' (1:ℝ)).const_mul x).exp

theorem low_deriv (x y : ℝ) (i : Fin 6) : HasDerivAt (fun r => low x y r i) (lowD x y i) 1 := by
  fin_cases i <;> simp [low, lowD] <;> first | exact exponential_deriv _ | exact hasDerivAt_const _ _

theorem high_deriv (x y : ℝ) (i : Fin 6) :
    HasDerivAt (fun r => high x y r i) (highD x y i) 1 := by
  fin_cases i <;> simp [high, highD] <;> first | exact exponential_deriv _ | exact hasDerivAt_const _ _

theorem tail_signs (hh : 0 < h) (X : Fin 3 → ℝ) (r : ℝ) (w : Fin 6 → ℝ)
    (hp : ∀ a, 0 ≤ pairing w ((model hh).cell X r a ∘ six)) :
    0 ≤ pairing w (low (X 1-X 0) (X 2-X 0) r) ∧
    0 ≤ pairing w (high (X 1-X 0) (X 2-X 0) r) := by
  let s := exp ((X 1 - X 0)*r)
  let t := exp ((X 2 - X 0)*r)
  have hz (z) (h0 : 0 < z) : 0 ≤ score h s t w z := by
    obtain ⟨k,hk,he⟩ := scaled hh X r z h0 w
    exact nonneg_of_mul_nonneg_right (he ▸ hp _) hk
  have hsign := tails hh (show 0 < s from exp_pos _) (show 0 < t from exp_pos _) hz
  simp only [s,t] at hsign
  simp [pairing_six, low, high, add_mul, exp_add]
  constructor <;> linarith only [hsign.1,hsign.2]

theorem score_zero (hh : 0 < h) (X : Fin 3 → ℝ) (w : Fin 6 → ℝ)
    (hz : ∀ a, pairing w ((model hh).cell X 1 a ∘ six) = 0) :
    ∀ z, 0 < z → score h (exp (X 1-X 0)) (exp (X 2-X 0)) w z = 0 := by
  intro z hp
  obtain ⟨k,hk,he⟩ := scaled hh X 1 z hp w
  simp only [hz, mul_one] at he
  exact (mul_eq_zero.mp he.symm).resolve_left hk.ne'

theorem distinct_fails (hh : 0 < h) (hne : h ≠ 1) (X : Fin 3 → ℝ)
    (h01 : X 0 < X 1) (h12 : X 1 < X 2) : ¬ (model hh).Identifies X := by
  intro hi
  obtain ⟨w,hw⟩ := tangent (six_mixed _ X) hi 1
  let x := X 1-X 0
  let y := X 2-X 0
  have hL := hw.sign _ _ (low_deriv x y) (fun r u h0 => (tail_signs hh X r u h0).1)
  have hH := hw.sign _ _ (high_deriv x y) (fun r u h0 => (tail_signs hh X r u h0).2)
  simp [pairing_six,lowD,highD,Real.exp_add] at hL hH
  have hq := score_zero hh X w hw.vanish
  have he := impossible hh hne (show 0 < x from sub_pos.mpr h01)
    (show x < y from sub_lt_sub_right h12 _) rfl rfl hq
  have h' := he (by dsimp [x,y] at *; linarith only [hL])
    (by dsimp [x,y] at *; linarith only [hH])
  simp only [mul_eq_zero, mul_ne_zero (exp_pos _).ne' (exp_pos _).ne',
    (exp_pos _).ne', false_or] at h'
  have h0 : w = 0 := by
    obtain ⟨a,b,c,d,e,f⟩ := h'
    ext i; fin_cases i <;> simp [a,b,c,d,e,f]
  have := hw.unit
  simp [h0] at this

end Identification.Quad
