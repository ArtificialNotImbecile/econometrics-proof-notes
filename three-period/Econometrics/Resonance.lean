import Econometrics.Duo

/-! When q = 2p a squared single exponential and a product of two odds
share a frequency. A signed combination of five paths exploits this. -/
noncomputable section
open Real MeasureTheory Finset
namespace Identification.Duo
open Quad Link
variable {L : Link} (E : Duo L)

def centered : Fin 3 → ℝ := ![-1,0,1]
def contrast (A B u : ℝ) : Fin 6 → ℝ :=
  ![-A^2*u^3*(u^2-1), A^2*u^2*(u^2-1), 0, -B, B*u^2*(1+u), -B*u^5]

def remainder (A B u r x y : ℝ) :=
    A^2*x*u^2*(u^2-1)
  + B*x^2*(r*((u^4-r)+(u^3-u))+u^2*(u^2-1))
  + B*x*y*r*((u^4-r^3)+(r*u+r^2)*(u+1)*(u^2-1))
  + B*y^2*r^2*(r+u)*(u^3-r^2)

theorem factor (A B u r x y : ℝ) (h : A^2*y = B*x^2) :
    pairing (contrast A B u) (mix6 (x+y) (x*r+y*r^2) (x*r^2+y*r^4)) =
      (r-u) * remainder A B u r x y := by
  simp [pairing_six,contrast,mix6,remainder]
  linear_combination (r^2-u)*u^2*(u^2-1)*h

theorem rem_pos {A B u r x y : ℝ} (ha : 0 < A) (hb : 0 < B) (hu : 1 < u)
    (hr : 0 < r) (hl : r < u) (hx : 0 < x) (hy : 0 < y) :
    0 < remainder A B u r x y := by
  have hp := zero_lt_one.trans hu
  have h1 := sub_pos.mpr (one_lt_pow hu (by decide : (2:ℕ) ≠ 0))
  have h2 : u^2 < u^3 := by nlinarith [mul_pos (sq_pos_of_pos hp) (sub_pos.mpr hu)]
  have h3 : u^3 < u^4 := by nlinarith [mul_pos (pow_pos hp 3) (sub_pos.mpr hu)]
  have h4 : u < u^3 := by nlinarith
  have h5 := sub_pos.mpr (hl.trans (h4.trans h3))
  have h6 := sub_pos.mpr ((pow_lt_pow_left hl hr.le (by decide : (3:ℕ) ≠ 0)).trans h3)
  have h7 := sub_pos.mpr ((pow_lt_pow_left hl hr.le (by decide : (2:ℕ) ≠ 0)).trans h2)
  have h8 := sub_pos.mpr h4
  unfold remainder
  positivity

theorem evaluate (h : E.q = 2*E.p) (u b a : ℝ) :
    pairing (contrast E.A E.B u) (L.cell centered b a ∘ six) =
      L.cell centered b a (emptyPath 3) *
        ((exp (E.p*b) - u) * remainder E.A E.B u (exp (E.p*b))
          (E.A*exp (E.p*(a-b))) (E.B*exp (E.q*(a-b)))) := by
  rw [mixed_score]
  have et (x : ℝ) : exp (2*x) = exp x ^ 2 := by rw [two_mul,exp_add,sq]
  have hq : exp (E.q*b) = exp (E.p*b)^2 := by
    rw [h,mul_assoc,et]
  have he (p : ℝ) : exp (p*a) = exp (p*(a-b))*exp (p*b) := by
    rw [← exp_add]; congr 1; ring
  have he' (p : ℝ) : exp (p*(a+b)) = exp (p*(a-b))*exp (p*b)^2 := by
    rw [← et, ← exp_add]; congr 1; ring
  have hw : E.A^2 * (E.B*exp (E.q*(a-b))) = E.B*(E.A*exp (E.p*(a-b)))^2 := by
    rw [h,mul_assoc (2:ℝ),et]; ring
  rw [← factor _ _ _ _ _ _ hw]
  congr 1
  simp [centered,E.eqn,he',he,hq,← sub_eq_add_neg]
  congr 2; ring_nf!

theorem separate (h : E.q = 2*E.p) {b c : ℝ} (hb : 0 < b) (hc : c < b)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (∀ y, L.law centered b μ y = L.law centered c ν y) → False := by
  apply no_equal_laws (contrast E.A E.B (exp (E.p*b)))
  · intro a; rw [E.evaluate h]; simp
  · intro a; rw [E.evaluate h]
    have hl := exp_lt_exp.mpr (mul_lt_mul_of_pos_left hc E.hp)
    apply mul_neg_of_pos_of_neg (L.empty_pos _ _ _)
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hl) (rem_pos E.ha E.hb
      (one_lt_exp_iff.mpr (mul_pos E.hp hb)) (exp_pos _) hl
      (mul_pos E.ha (exp_pos _)) (mul_pos E.hb (exp_pos _)))

theorem rev_law (L : Link) (b : ℝ) (μ : Measure ℝ) (y : Outcome 3) :
    L.law centered (-b) μ y = L.law centered b μ (y ∘ Equiv.swap 0 2) := by
  let e : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  apply integral_congr_ae
  apply Filter.eventually_of_forall
  intro a
  have hx (i) : centered (e i) = -centered i := by
    fin_cases i; change (1:ℝ) = -(-1); ring; change (0:ℝ) = -0; ring; rfl
  have hy (i) : e (e i) = i := Equiv.swap_apply_self _ _ _
  unfold cell
  change (∏ i, bern (L.F (a + centered i * -b)) (y i)) = ∏ j, bern (L.F (a + centered j * b)) ((y ∘ e) j)
  rw [← Equiv.prod_comp e (fun j => bern (L.F (a + centered j * b)) ((y ∘ e) j))]
  simp only [Function.comp_apply,hx,hy,neg_mul,mul_neg]

theorem ordered (h : E.q = 2*E.p) {b c : ℝ} (hc : c < b)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ho : ∀ y, L.law centered b μ y = L.law centered c ν y) : False := by
  by_cases hb : 0 < b
  · exact E.separate h hb hc μ ν ho
  apply E.separate h (neg_pos.mpr (hc.trans_le (not_lt.mp hb))) (neg_lt_neg hc) ν μ
  intro y; rw [rev_law,rev_law,ho]

theorem three_suffices (h : E.q = 2*E.p) : L.Identifies centered := by
  rw [identifies_iff]
  intro b c μ ν _ _ he
  rcases lt_trichotomy c b with e|e|e
  · exact (E.ordered h e μ ν he).elim
  · exact e.symm
  · exact (E.ordered h e ν μ (fun i => (he i).symm)).elim

theorem minimum_three (h : E.q = 2*E.p) : L.Minimum 3 :=
  sharp E.no_pair ⟨_,E.three_suffices h⟩
end Identification.Duo
