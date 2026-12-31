import Econometrics.Certificate

/-! Collision certificates for arbitrary finite outcome spaces. -/
noncomputable section
open MeasureTheory Set FiniteDimensional
namespace Identification
variable {Y : Type} [Fintype Y] [Nonempty Y] {f : ℝ → ℝ → Y → ℝ}

def difference (f : ℝ → ℝ → Y → ℝ) (b c : ℝ) (x : ℝ × ℝ) :=
  f b x.1 - f c x.2

def Witness (f : ℝ → ℝ → Y → ℝ) (b c : ℝ) {k : ℕ} (x : Fin k → ℝ × ℝ) :=
  let z := difference f b c ∘ x
  IsUnit (gram z).det ∧ (∀ i, 0 < weights z i) ∧
  (∑ i, weights z i) = 1 ∧ (∑ i, weights z i • z i) = 0

def Passes (f : ℝ → ℝ → Y → ℝ) :=
  ∀ b c, b ≠ c → ∀ k, k ≤ Fintype.card Y → ∀ x : Fin k → ℝ × ℝ, ¬ Witness f b c x

theorem finite_witness (hf : Regular f) {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {b c : ℝ}
    (he : (∫ a, f b a ∂μ) = (∫ a, f c a ∂ν)) :
    ∃ k ≤ Fintype.card Y, ∃ x : Fin k → ℝ × ℝ, Witness f b c x := by
  classical
  have hi := hf.integrable b Prod.fst continuous_fst (μ.prod ν)
  have hj := hf.integrable c Prod.snd continuous_snd (μ.prod ν)
  have hzero : (∫ a, difference f b c a ∂μ.prod ν) = 0 := by
    unfold difference
    rw [integral_sub hi hj, integral_fun_fst, integral_fun_snd, he]
    simp
  obtain ⟨ι, inst, z, w, hz, ha, hp, hw, hv⟩ :=
    eq_pos_convex_span_of_mem_convexHull (zero_in_hull (μ := μ.prod ν)
      (g := difference f b c) (hi.sub hj) hzero)
  have pre (i : ι) := hz (mem_range_self i)
  choose x hx using pre
  let e := (Fintype.equivFin ι).symm
  let v := z ∘ e
  have heq : difference f b c ∘ (x ∘ e) = v := funext fun i => hx (e i)
  have hsum (i : Fin (Fintype.card ι)) : ∑ y, v i y = 0 := by
    rw [← heq]
    simp only [Function.comp_apply, difference, Pi.sub_apply, Finset.sum_sub_distrib, hf.mass,
      sub_self]
  have hi' := translated_independent (ha.comp_embedding e.toEmbedding) hsum
  have hk := hi'.fintype_card_le_finrank
  rw [finrank_pi, Fintype.card_fin] at hk
  have hw' : ∑ i, w (e i) = 1 := (e.sum_comp w).trans hw
  have hv' : ∑ i, w (e i) • v i = 0 := (e.sum_comp (fun i => w i • z i)).trans hv
  obtain ⟨hu,he'⟩ := recover (z := v) (w := w ∘ e) hi' hw' hv'
  refine ⟨_, hk, x ∘ e, ?_⟩
  unfold Witness
  rw [heq]
  exact ⟨hu, by rw [he']; exact fun i => hp _, by rw [he']; exact hw', by rw [he']; exact hv'⟩

theorem collision {J : Type} [Fintype J] (hf : Regular f) {b c : ℝ} (x : J → ℝ × ℝ)
    (w : J → ℝ) (hp : ∀ i, 0 < w i) (hw : ∑ i, w i = 1)
    (hz : ∑ i, w i • difference f b c (x i) = 0) (h : Identified f) : b = c := by
  let a := fun i => (x i).1
  let a' := fun i => (x i).2
  letI := prob_atomic a w hp hw
  letI := prob_atomic a' w hp hw
  apply h b c (atomic a w) (atomic a' w)
  rw [atomic_integral hf b a w hp, atomic_integral hf c a' w hp]
  simp only [difference, smul_sub, Finset.sum_sub_distrib, sub_eq_zero] at hz
  exact hz

/-- Point identification in levels is equivalent to a bounded family of
finite matrix tests involving only evaluations of the conditional law. -/
theorem criterion (hf : Regular f) : Identified f ↔ Passes f := by
  constructor
  · intro h b c hne k _ x hx
    obtain ⟨_,hp,hw,hz⟩ := hx
    exact hne (collision hf x _ hp hw hz h)
  · intro h b c μ ν _ _ he
    by_contra hne
    obtain ⟨k,hk,x,hx⟩ := finite_witness hf he
    exact h b c hne k hk x hx

end Identification
