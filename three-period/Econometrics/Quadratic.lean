import Econometrics.QuadraticAlgebra
import Econometrics.Two
import Econometrics.Link
import Mathlib.Data.Fin.Tuple.Sort

noncomputable section
open Real MeasureTheory Finset
namespace Identification.Quad
open Link
variable {h : ℝ}

/-- The same link as in the four-period argument. -/
def model (hh : 0 < h) : Link where
  F := Binary.link h
  cont := Binary.link_continuous hh
  mono := Binary.link_strictMono hh
  left := (Binary.link_limits hh).1
  right := (Binary.link_limits hh).2
  lo := by
    intro z
    apply div_pos _ (Binary.total_pos hh (exp_pos z))
    unfold Binary.num; positivity
  hi := by
    intro z
    apply (div_lt_one (Binary.total_pos hh (exp_pos z))).mpr
    unfold Binary.total Binary.den
    linarith [exp_pos z]

def six : Fin 6 → Outcome 3 :=
  ![![true,false,false], ![false,true,false], ![false,false,true],
    ![false,true,true], ![true,false,true], ![true,true,false]]
def four : Fin 4 → Outcome 3 := ![six 0, six 2, six 3, six 5]

theorem enumerate (y : Outcome 3) (he : y ≠ emptyPath 3) (hf : y ≠ fullPath 3) :
    ∃ i, y = six i := by
  have h : ∀ z : Outcome 3, z = emptyPath 3 ∨ z = fullPath 3 ∨
      z = six 0 ∨ z = six 1 ∨ z = six 2 ∨ z = six 3 ∨ z = six 4 ∨ z = six 5 := by
    intro z
    have hz : z = ![z 0,z 1,z 2] := by ext i; fin_cases i <;> rfl
    rw [hz]
    cases z 0 <;> cases z 1 <;> cases z 2 <;>
      simp [six,emptyPath,fullPath,Function.funext_iff,Fin.forall_fin_succ]
    decide
  rcases h y with h|h|h|h|h|h|h|h
  · contradiction
  · contradiction
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩
  · exact ⟨3,h⟩
  · exact ⟨4,h⟩
  · exact ⟨5,h⟩

theorem six_mixed (L : Link) (X : Fin 3 → ℝ) : Mixed L X six := by
  constructor
  · intro i; fin_cases i <;> simp [six,emptyPath,Function.funext_iff,Fin.forall_fin_succ]; decide
  · intro i; fin_cases i <;> simp [six,fullPath,Function.funext_iff,Fin.forall_fin_succ]; decide
  · intro y he hf
    obtain ⟨i,rfl⟩ := enumerate y he hf
    exact ⟨i, fun _ _ => rfl⟩

theorem four_mixed (L : Link) {X : Fin 3 → ℝ} (he : X 0 = X 1) :
    Mixed L X four := by
  constructor
  · intro i; fin_cases i <;> simp [four,six,emptyPath,Function.funext_iff,Fin.forall_fin_succ]; decide
  · intro i; fin_cases i <;> simp [four,six,fullPath,Function.funext_iff,Fin.forall_fin_succ]; decide
  · intro y h0 hf
    obtain ⟨i,rfl⟩ := enumerate y h0 hf
    fin_cases i
    · exact ⟨0, by intros; rfl⟩
    · refine ⟨0,?_⟩; intro b a
      simp [cell,Fin.prod_univ_succ,four,six,bern,he]; ring
    · exact ⟨1, by intros; rfl⟩
    · exact ⟨2, by intros; rfl⟩
    · refine ⟨2,?_⟩; intro b a
      simp [cell,Fin.prod_univ_succ,four,six,bern,he]; ring
    · exact ⟨3, by intros; rfl⟩

def score (h s t : ℝ) (w : Fin 6 → ℝ) (x : ℝ) :=
  Q h s t (w 0) (s*w 1) (t*w 2) (s*t*w 3) (t*w 4) (s*w 5) x

theorem failure (hh : 0 < h) (z : ℝ) :
    1 - Binary.link h z = Binary.den (exp z) / Binary.total h (exp z) := by
  have ht := Binary.total_pos hh (exp_pos z)
  unfold Binary.link Binary.prob
  field_simp
  unfold Binary.total
  ring

theorem pairing_six (w v : Fin 6 → ℝ) : pairing w v =
    w 0*v 0 + (w 1*v 1 + (w 2*v 2 + (w 3*v 3 + (w 4*v 4 + w 5*v 5)))) := by
  simp only [pairing,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  rfl

set_option maxHeartbeats 1500000 in
theorem expand (hh : 0 < h) (X : Fin 3 → ℝ) (b a s t x : ℝ)
    (es : exp (a + X 1*b) = s*x) (et : exp (a + X 2*b) = t*x)
    (ex : exp (a + X 0*b) = x) (w : Fin 6 → ℝ) :
    pairing w ((model hh).cell X b a ∘ six) =
    x * score h s t w x /
      (Binary.total h x * (Binary.total h (s*x) * Binary.total h (t*x))) := by
  rw [pairing_six]
  simp only [Function.comp_apply]
  rw [show six 5 = ![true,true,false] from rfl, show six 4 = ![true,false,true] from rfl,
      show six 3 = ![false,true,true] from rfl]
  simp [cell, Fin.prod_univ_succ, six, bern, model,
    failure hh]
  simp only [Binary.link, Binary.prob, es, et, ex, div_mul_div_comm]
  simp only [← mul_div_assoc, ← add_div]
  congr 1
  unfold score Q Binary.num Binary.den
  ring!

theorem scaled (hh : 0 < h) (X : Fin 3 → ℝ) (b x : ℝ) (hx : 0 < x)
    (w : Fin 6 → ℝ) :
    let s := exp ((X 1 - X 0)*b)
    let t := exp ((X 2 - X 0)*b)
    ∃ k : ℝ, 0 < k ∧ pairing w ((model hh).cell X b (log x - X 0*b) ∘ six) =
      k * score h s t w x := by
  dsimp only
  have e (i) : exp (log x - X 0*b + X i*b) = exp ((X i-X 0)*b)*x := by
    rw [show log x - X 0*b + X i*b = (X i-X 0)*b + log x by ring, exp_add, exp_log hx]
  rw [expand hh X b _ _ _ x (e 1) (e 2) (by rw [sub_add_cancel, exp_log hx])]
  rw [mul_comm x (score ..), mul_div_assoc, mul_comm (score ..)]
  exact ⟨_, div_pos hx (mul_pos (Binary.total_pos hh hx) (mul_pos
    (Binary.total_pos hh (mul_pos (exp_pos _) hx)) (Binary.total_pos hh (mul_pos (exp_pos _) hx)))),
    rfl⟩

end Identification.Quad
