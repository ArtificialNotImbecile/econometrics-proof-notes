import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Tactic

noncomputable section
open Real
namespace Identification.Rigidity
variable {x y : ℝ}
def tri (x y a u v t : ℝ) := a + u * exp (t*x) + v * exp (t*y)

theorem tri_zero {a u v r s t : ℝ}
    (hs : (0 < x ∧ x < y) ∨ (x = 0 ∧ y ≠ 0 ∧ u = 0))
    (hr : r < s) (ht : s < t) (h₁ : tri x y a u v r = 0)
    (h₂ : tri x y a u v s = 0) (h₃ : tri x y a u v t = 0) :
    a=0 ∧ u=0 ∧ v=0 := by
  let f := tri x y a u v
  let g := fun z => u * (exp (z*x)*x) + v * (exp (z*y)*y)
  have hd (z : ℝ) : HasDerivAt f (g z) z := by
    have der (k : ℝ) : HasDerivAt (fun z => exp (z*k)) (exp (z*k)*k) z := by
      simpa using ((hasDerivAt_id' z).mul_const k).exp
    exact (((der x).const_mul u).const_add a).add ((der y).const_mul v)
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun z => (hd z).continuousAt
  have mid (l m : ℝ) (h : l<m) (e : f l=f m) :
      ∃ z ∈ Set.Ioo l m, u*x + v*y * exp (z*(y-x)) = 0 := by
    obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_zero h hf.continuousOn e (fun i _ => hd i)
    refine ⟨z,hz,?_⟩
    apply mul_left_cancel₀ (exp_pos (z*x)).ne'
    rw [mul_sub,exp_sub,mul_zero]
    dsimp only [g] at he
    field_simp
    linear_combination he
  obtain ⟨i,hi,hi'⟩ := mid r s hr (h₁.trans h₂.symm)
  obtain ⟨j,hj,hj'⟩ := mid s t ht (h₂.trans h₃.symm)
  have hx : y-x ≠ 0 := by
    rcases hs with ⟨_,h⟩ | ⟨e,h,_⟩
    · exact (sub_pos.mpr h).ne'
    · rwa [e,sub_zero]
  have hy : y ≠ 0 := by rcases hs with ⟨h,k⟩|⟨_,h,_⟩; exact (h.trans k).ne'; exact h
  have hn : exp (i*(y-x)) - exp (j*(y-x)) ≠ 0 := sub_ne_zero.mpr
    (fun e => (hi.2.trans hj.1).ne (mul_right_cancel₀ hx (exp_injective e)))
  have hz : v=0 := by
    apply mul_right_cancel₀ (mul_ne_zero hy hn)
    linear_combination hi' - hj'
  have hu : u=0 := by
    rcases hs with ⟨h,_⟩|⟨_,_,h⟩
    · simp [hz,h.ne'] at hi'
      exact hi'
    · exact h
  simp [tri,hz,hu] at h₁
  exact ⟨h₁,hu,hz⟩

end Identification.Rigidity
