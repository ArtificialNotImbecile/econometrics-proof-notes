import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! Four observations at two index levels. The nuisance distribution may change
between the two models. Each cell is ONE ordered path with the indicated
numbers of successes, without binomial coefficients. -/
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Binary

def num (h x : ℝ) := x * (1 + h*x)
def den (x : ℝ) := 1 + x
def total (h x : ℝ) := num h x + den x
def odds (h x : ℝ) := num h x / den x
def prob (h x : ℝ) := num h x / total h x

def block (h x : ℝ) : Fin 3 → ℝ :=
  ![den x ^ 2, num h x * den x, num h x ^ 2]

def cell (h x y : ℝ) (i j : Fin 3) : ℝ :=
  (block h x i * block h y j) / (total h x ^ 2 * total h y ^ 2)

def coeff (h s : ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![0, s - s^2, h - s],
    ![s^3 - s^2, -2*h*s^2 - s^3 + 4*s^2 - s, s - s^2],
    ![h*s^4 - s^3, s^3 - s^2, 0]]

def test (h s : ℝ) (p : Fin 3 → Fin 3 → ℝ) :=
  ∑ i, ∑ j, coeff h s i j * p i j

theorem total_pos {h x : ℝ} (hh : 0 < h) (hx : 0 < x) : 0 < total h x := by
  unfold total num den
  positivity

theorem block_bound {h x : ℝ} (hh : 0 < h) (hx : 0 < x) (i : Fin 3) :
    0 ≤ block h x i ∧ block h x i ≤ total h x ^ 2 := by
  have ha : 0 < num h x := by unfold num; positivity
  have hb : 0 < den x := by unfold den; positivity
  fin_cases i <;> simp [block, total] <;> constructor <;>
    nlinarith [mul_pos ha hb, sq_nonneg (num h x), sq_nonneg (den x)]

theorem cell_bound {h x y : ℝ} (hh : 0 < h) (hx : 0 < x) (hy : 0 < y) (i j : Fin 3) :
    0 ≤ cell h x y i j ∧ cell h x y i j ≤ 1 := by
  obtain ⟨hi,hi'⟩ := block_bound hh hx i
  obtain ⟨hj,hj'⟩ := block_bound hh hy j
  have dx := total_pos hh hx
  have dy := total_pos hh hy
  unfold cell
  exact ⟨by positivity, (div_le_one (by positivity)).2
    (mul_le_mul hi' hj' hj (sq_nonneg _))⟩

set_option maxHeartbeats 2000000 in
theorem factor (h s x y : ℝ) :
    test h s (cell h x y) =
    (s*x - y) * (h*y*(x+1) + s*(h*x+1)) * (h*s*y*x + h*y + h*s*x + 1) *
    ((s-1)*(1+h*y*x) + h*(s*x-y) + (s*y-x)) /
    (total h x ^ 2 * total h y ^ 2) := by
  simp [test, Fin.sum_univ_succ, coeff, cell, block, ← mul_div_assoc, ← add_div]
  unfold num den
  ring

theorem zero_at_truth (h s x : ℝ) : test h s (cell h x (s*x)) = 0 := by
  rw [factor]
  simp

theorem separation {h s x y : ℝ} (hh : 0 < h) (hs : 0 < s) (hx : 0 < x)
    (hy : 0 < y) (h₁ : y < s*x) (h₂ : x ≤ s*y) :
    0 < test h s (cell h x y) := by
  have h₃ : 1 < s := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_right h hx.le, mul_le_mul_of_nonneg_right h hy.le]
  have h₄ := sub_pos.mpr h₁
  have h₅ := sub_nonneg.mpr h₂
  have h₆ := sub_pos.mpr h₃
  have dx := total_pos hh hx
  have dy := total_pos hh hy
  rw [factor]
  positivity

/-- Mixture over an arbitrary Borel probability measure on real intercepts. -/
def law (h a b : ℝ) (μ : Measure ℝ) (i j : Fin 3) : ℝ :=
  ∫ z, cell h (a * Real.exp z) (b * Real.exp z) i j ∂μ

variable {h a b s r : ℝ} {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem integrable_cell (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hh : 0 < h) (ha : 0 < a) (hb : 0 < b) (i j : Fin 3) :
    Integrable (fun z => cell h (a * Real.exp z) (b * Real.exp z) i j) μ := by
  apply (integrable_const (μ := μ) (1 : ℝ)).mono'
  · apply Continuous.aestronglyMeasurable
    unfold cell
    apply Continuous.div
    · fin_cases i <;> fin_cases j <;> simp [block, num, den] <;> fun_prop
    · unfold total num den
      fun_prop
    · intro z
      exact ne_of_gt (mul_pos (pow_pos (total_pos hh (mul_pos ha (Real.exp_pos z))) 2)
        (pow_pos (total_pos hh (mul_pos hb (Real.exp_pos z))) 2))
  · apply Filter.eventually_of_forall
    intro z
    obtain ⟨h0,h1⟩ := cell_bound hh (mul_pos ha (Real.exp_pos z))
      (mul_pos hb (Real.exp_pos z)) i j
    exact (Real.norm_of_nonneg h0).le.trans h1

theorem commute (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ)
    (hh : 0 < h) (ha : 0 < a) (hb : 0 < b) :
    (let f := fun z => test h s (cell h (a * Real.exp z) (b * Real.exp z))
     Integrable f μ ∧ test h s (law h a b μ) = ∫ z, f z ∂μ) := by
  let F := fun (i j : Fin 3) (z : ℝ) =>
    coeff h s i j * cell h (a * Real.exp z) (b * Real.exp z) i j
  have hF (i j : Fin 3) : Integrable (F i j) μ :=
    (integrable_cell μ hh ha hb i j).const_mul _
  have hG (i : Fin 3) : Integrable (fun z => ∑ j, F i j z) μ :=
    integrable_finset_sum _ fun j _ => hF i j
  constructor
  · exact integrable_finset_sum _ fun i _ => hG i
  · change _ = ∫ z, ∑ i, ∑ j, F i j z ∂μ
    rw [integral_finset_sum _ (fun i _ => hG i)]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finset_sum _ (fun j _ => hF i j)]
    simp only [F, integral_mul_left, law]

theorem at_truth (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hh : 0 < h) (ha : 0 < a) (hs : 0 < s) :
    test h s (law h a (s*a) μ) = 0 := by
  rw [(commute μ s hh ha (mul_pos hs ha)).2]
  simp only [mul_assoc s a, zero_at_truth, integral_zero]

theorem positive_test (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hh : 0 < h) (ha : 0 < a) (hb : 0 < b) (hs : 0 < s)
    (hlt : b < s*a) (hle : a ≤ s*b) : 0 < test h s (law h a b μ) := by
  obtain ⟨hint,heq⟩ := commute μ s hh ha hb
  let f := fun z => test h s (cell h (a * Real.exp z) (b * Real.exp z))
  have hp (z : ℝ) : 0 < f z := by
    apply separation hh hs (mul_pos ha (Real.exp_pos z)) (mul_pos hb (Real.exp_pos z))
    · rw [← mul_assoc]
      exact mul_lt_mul_of_pos_right hlt (Real.exp_pos z)
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hle (Real.exp_pos z).le
  have hu : Function.support f = Set.univ := Set.eq_univ_of_forall fun z => (hp z).ne'
  rw [heq, integral_pos_iff_support_of_nonneg (f := f) (fun z => (hp z).le) hint, hu]
  simp

theorem reverse_law (h a b : ℝ) (μ : Measure ℝ) (i j : Fin 3) :
    law h b a μ i j = law h a b μ j i := by
  unfold law cell
  simp only [mul_comm (block h (b * _) i), mul_comm (total h (b * _) ^ 2)]

theorem ordered_distinct (hh : 0 < h) (hr : 0 < r) (hs : 0 < s) (hlt : r < s) :
    law h 1 r μ ≠ law h 1 s ν := by
  intro heq
  rcases le_total 1 (s*r) with hsr | hsr
  · have hpos := positive_test μ hh one_pos hr hs (by simpa using hlt) hsr
    have hzero := at_truth ν hh one_pos hs
    rw [mul_one, ← heq] at hzero
    exact hpos.ne' hzero
  · have heq' : law h s 1 ν = law h r 1 μ := by
      funext i j
      rw [reverse_law, reverse_law h 1 r, heq]
    have hi := inv_pos.mpr hr
    have hpos := positive_test ν hh hs one_pos hi
      (by rw [← div_eq_inv_mul]; exact (one_lt_div hr).2 hlt)
      (by rw [mul_one, ← one_div]; exact (le_div_iff hr).2 hsr)
    have hzero := at_truth μ hh hr hi
    rw [inv_mul_cancel hr.ne', ← heq'] at hzero
    exact hpos.ne' hzero

theorem identified (hh : 0 < h) (hr : 0 < r) (hs : 0 < s)
    (heq : law h 1 r μ = law h 1 s ν) : r = s := by
  rcases lt_trichotomy r s with hlt | e | hgt
  · exact (ordered_distinct hh hr hs hlt heq).elim
  · exact e
  · exact (ordered_distinct hh hs hr hgt heq.symm).elim

theorem slope_identified (hh : 0 < h) (β β' : ℝ)
    (heq : law h 1 (Real.exp β) μ = law h 1 (Real.exp β') ν) : β = β' :=
  Real.exp_injective (identified hh (Real.exp_pos _) (Real.exp_pos _) heq)

end Binary
