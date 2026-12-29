import Econometrics.Binary

/-! An explicit link outside both finite positive exponential families. -/
noncomputable section
open Real Filter MeasureTheory
open scoped BigOperators Topology
namespace Binary

def link (h u : ℝ) := prob h (exp u)

theorem link_strictMono {h : ℝ} (hh : 0 < h) : StrictMono (link h) := by
  intro a b hab
  have hx := exp_pos a
  have hy := exp_pos b
  have hp : 0 < exp b - exp a := sub_pos.mpr (exp_lt_exp.mpr hab)
  unfold link prob
  apply (div_lt_div_iff (total_pos hh hx) (total_pos hh hy)).mpr
  have hpos : 0 < (exp b - exp a) * (1 + h * (exp a + exp b + exp a * exp b)) :=
    by positivity
  unfold total num den
  linarith only [hpos]

theorem link_continuous {h : ℝ} (hh : 0 < h) : Continuous (link h) := by
  unfold link prob
  apply Continuous.div
  · unfold num; fun_prop
  · unfold total num den; fun_prop
  · exact fun x => (total_pos hh (exp_pos x)).ne'

theorem link_limits {h : ℝ} (hh : 0 < h) :
    Tendsto (link h) atBot (𝓝 0) ∧ Tendsto (link h) atTop (𝓝 1) := by
  constructor
  · have hc : ContinuousAt (prob h) 0 := by
      unfold prob total num den
      fun_prop (disch := norm_num)
    have := hc.tendsto.comp Real.tendsto_exp_atBot
    simpa [link, Function.comp_def, prob, total, num, den] using this
  · let g : ℝ → ℝ := fun x => (x + h) / (h + 2*x + x^2)
    have hc : ContinuousAt g 0 := by dsimp [g]; fun_prop (disch := positivity)
    have hg := hc.tendsto.comp (tendsto_inv_atTop_zero.comp Real.tendsto_exp_atTop)
    have h0 : g 0 = 1 := by simp [g, hh.ne']
    rw [h0] at hg
    apply hg.congr
    intro u
    simp only [Function.comp_apply, g, link, prob, total, num, den]
    field_simp
    ring

theorem link_odds {h : ℝ} (hh : 0 < h) (u : ℝ) :
    link h u / (1-link h u) = odds h (exp u) := by
  have ht := total_pos hh (exp_pos u)
  have hd : 0 < den (exp u) := by unfold den; positivity
  unfold link prob odds
  rw [show 1 - num h (exp u) / total h (exp u) = den (exp u) / total h (exp u) from by
    field_simp; unfold total; ring]
  field_simp

/-- Includes arbitrary real exponents, arbitrary finite support and zero weights. -/
def ExpSum (f : ℝ → ℝ) : Prop :=
  ∃ (n : ℕ) (w exponents : Fin n → ℝ), (∀ i, 0 ≤ w i) ∧
    ∀ u, f u = ∑ i, w i * exp (exponents i * u)

theorem midpoint {f : ℝ → ℝ} (hf : ExpSum f) (a b : ℝ) :
    f (a+b) ^ 2 ≤ f (a+a) * f (b+b) := by
  obtain ⟨n, w, l, hw, e⟩ := hf
  let g (x : ℝ) (i : Fin n) := √(w i) * exp (l i * x)
  have he (x y : ℝ) : f (x+y) = ∑ i, g x i * g y i := by
    rw [e]
    apply Finset.sum_congr rfl
    intro i _
    simp only [g, mul_add, exp_add]
    rw [mul_mul_mul_comm (√(w i)) _ (√(w i)), Real.mul_self_sqrt (hw i)]
  rw [he, he, he]
  simpa only [sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (g a) (g b)

theorem outside_odds : ¬ ExpSum (fun u => link 2 u / (1-link 2 u)) := by
  intro e
  have h := midpoint e 0 (log 2)
  simp only [link_odds (by norm_num : (0:ℝ) < 2), Real.exp_add,
    Real.exp_zero, Real.exp_log (by norm_num : (0:ℝ) < 2)] at h
  norm_num [odds, num, den] at h

theorem outside_inverse : ¬ ExpSum (fun u => (1-link 2 u) / link 2 u) := by
  intro e
  have h := midpoint e (log (1/2)) 0
  simp only [← inv_div (link 2 _) (1-link 2 _),
    link_odds (by norm_num : (0:ℝ) < 2), Real.exp_add, Real.exp_zero,
    Real.exp_log (by norm_num : (0:ℝ) < 1/2)] at h
  norm_num [odds, num, den] at h

def pair (p : ℝ) (i : Fin 3) := p^i.val * (1-p)^(2-i.val)

/-- Probability for a particular ordered pattern with i successes at x=0
and j successes at x=1, with covariate sequence (0,0,1,1). -/
def pathProbability (h β : ℝ) (μ : Measure ℝ) (i j : Fin 3) :=
  ∫ z, pair (link h z) i * pair (link h (z+β)) j ∂μ

theorem pair_block {h : ℝ} (hh : 0 < h) (z : ℝ) (i : Fin 3) :
    pair (link h z) i = block h (exp z) i / total h (exp z)^2 := by
  have ht := total_pos hh (exp_pos z)
  have he : 1 - link h z = den (exp z) / total h (exp z) := by
    unfold link prob
    field_simp
    unfold total
    ring
  unfold pair
  rw [he]
  fin_cases i <;> simp [link, prob, block, div_pow, div_mul_div_comm, sq]

theorem model_eq {h : ℝ} (hh : 0 < h) (β : ℝ) (μ : Measure ℝ) :
    pathProbability h β μ = law h 1 (exp β) μ := by
  funext i j
  unfold pathProbability law
  simp only [pair_block hh, exp_add, mul_comm (exp β), one_mul, div_mul_div_comm, cell]

theorem four_period_identification {h : ℝ} (hh : 0 < h) (β β' : ℝ)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (heq : ∀ i j, pathProbability h β μ i j = pathProbability h β' ν i j) :
    β = β' := by
  apply slope_identified (μ := μ) (ν := ν) hh β β'
  rw [← model_eq hh, ← model_eq hh]
  exact funext fun i => funext (heq i)

end Binary
