import Econometrics.Duo

/-! At nonresonant frequencies the six mixed paths involve five distinct
exponential modes in the latent index. -/
noncomputable section
open Real Finset
namespace Identification.Duo
open Quad Link
variable {L : Link} (E : Duo L)

def frequencies : Fin 5 → ℝ := ![E.p,E.q,2*E.p,E.p+E.q,2*E.q]

theorem five (hn : E.q ≠ 2*E.p) (a b c d e : ℝ)
    (hz : ∀ x, a * exp (E.p*x) + b * exp (E.q*x) + c * exp (2*E.p*x) +
      d * exp ((E.p+E.q)*x) + e * exp (2*E.q*x) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 := by
  let C : Fin 5 → ℝ := ![a,b,c,d,e]
  have inj : Function.Injective E.frequencies := by
    intro i j h
    have h1 := E.hp
    have h2 := E.hq
    fin_cases i <;> fin_cases j <;> simp [frequencies] at h ⊢ <;> first | exact hn h | exact hn h.symm | linarith
  have he (i : Fin 5) : C i = 0 := by
    apply RationalPanel.isolate univ (fun j => exp (E.frequencies j)) C i (mem_univ _)
    · exact fun _ _ _ h => inj (exp_injective h)
    · intro n _
      simp [Fin.sum_univ_succ,C,frequencies,← Real.exp_nat_mul]
      have h := hz (n:ℝ)
      simp only [mul_comm (n:ℝ)] at *
      linarith only [h]
  exact ⟨he 0,he 1,he 2,he 3,he 4⟩

def rel (x : ℝ) := exp ((E.q-E.p)*x)
def scale (x : ℝ) := exp (E.p*x)
def g (L : Link) (x y a b : ℝ) :=
  mix6 (L.odds a) (L.odds (a+x*b)) (L.odds (a+y*b))

theorem g_shift (X : Fin 3 → ℝ) (w : Fin 6 → ℝ) (a b : ℝ) :
    pairing w (L.cell X b (a-X 0*b) ∘ six) =
    L.cell X b (a-X 0*b) (emptyPath 3) *
      pairing w (g (L := L) (X 1-X 0) (X 2-X 0) a b) := by
  rw [mixed_score,sub_add_cancel,show a-X 0*b+X 1*b = a+(X 1-X 0)*b by ring,
      show a-X 0*b+X 2*b = a+(X 2-X 0)*b by ring]
  rfl

theorem rep (x a : ℝ) :
    L.odds (a+x) = E.scale x * (E.A*exp (E.p*a)+ E.rel x * (E.B*exp (E.q*a))) := by
  rw [E.eqn,scale,rel,mul_add,mul_add E.q,exp_add,exp_add]
  have he : exp (E.p*x)*exp ((E.q-E.p)*x) = exp (E.q*x) := by
    rw [← exp_add]; congr 1; ring
  rw [← he]
  ring

def relations (s t a u v b c d : ℝ) : Prop :=
    a+u+v = 0 ∧ a+s*u+t*v = 0 ∧ b+c+d = 0 ∧
      (s+t)*b+(1+t)*c+(1+s)*d = 0 ∧ s*t*b+t*c+s*d = 0

set_option maxHeartbeats 1000000 in
theorem eliminate (hn : E.q ≠ 2*E.p) (x y : ℝ) (w : Fin 6 → ℝ)
    (hz : ∀ a, pairing w (g (L := L) x y a 1) = 0) :
    relations (E.rel x) (E.rel y) (w 0) (E.scale x*w 1) (E.scale y*w 2)
      (E.scale x*E.scale y*w 3) (E.scale y*w 4) (E.scale x*w 5) := by
  let s := E.rel x
  let t := E.rel y
  let U := E.scale x
  let V := E.scale y
  have he := E.five hn
    (E.A*(w 0+U*w 1+V*w 2))
    (E.B*(w 0+s*(U*w 1)+t*(V*w 2)))
    (E.A^2*(U*V*w 3+V*w 4+U*w 5))
    (E.A*E.B*((s+t)*(U*V*w 3)+(1+t)*(V*w 4)+(1+s)*(U*w 5)))
    (E.B^2*(s*t*(U*V*w 3)+t*(V*w 4)+s*(U*w 5)))
  have hh := he (by
    intro a
    have hm := hz a
    simp only [g,mul_one,E.rep,E.eqn a] at hm
    simp [pairing_six,mix6] at hm
    simp only [s,t,U,V,two_mul,add_mul,exp_add]
    linear_combination hm)
  simp only [mul_eq_zero, E.ha.ne',E.hb.ne',pow_ne_zero 2 E.ha.ne',pow_ne_zero 2 E.hb.ne',
    false_or] at hh
  exact hh

theorem double_zero {s t a u v b c d : ℝ} (hs : 1 < s) (ht : s < t)
    (h : relations s t a u v b c d) : b = 0 ∧ c = 0 ∧ d = 0 := by
  obtain ⟨_,_,h₁,h₂,h₃⟩ := h
  have hb : b = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (sub_pos.mpr hs).ne' (sub_pos.mpr (hs.trans ht)).ne')
    linear_combination h₁ - h₂ + h₃
  have hc : c = 0 := by
    apply mul_left_cancel₀ (sub_pos.mpr ht).ne'
    rw [hb] at h₁ h₃
    linear_combination h₃ - s*h₁
  exact ⟨hb,hc,by linarith⟩
end Identification.Duo
