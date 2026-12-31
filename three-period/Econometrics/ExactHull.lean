import Mathlib.Tactic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.NormedSpace.AddTorsorBases
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.MeasureTheory.Constructions.Prod.Integral

/-! An exact finite representation. The attainable set need not be closed.
We choose a smallest a.e. subspace, then separate inside that subspace. -/
noncomputable section
open MeasureTheory Set FiniteDimensional
namespace Identification
variable {E Ω : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem surrounds {S : Set E} (hs : S.Nonempty)
    (h : ∀ f : E →ₗ[ℝ] ℝ, f ≠ 0 → ∃ x ∈ S, f x < 0) :
    (0 : E) ∈ convexHull ℝ S := by
  have htop : vectorSpan ℝ S = ⊤ := by
    by_contra hn
    obtain ⟨f, hf, hk⟩ := (vectorSpan ℝ S).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hn)
    obtain ⟨x,hx,hx'⟩ := h f hf
    obtain ⟨y,hy,hy'⟩ := h (-f) (neg_ne_zero.mpr hf)
    have hz : f (x - y) = 0 := hk (vsub_mem_vectorSpan ℝ hx hy)
    rw [map_sub] at hz
    change -f y < 0 at hy'
    linarith
  have hfull := (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty
    ℝ E E hs).mpr htop
  obtain ⟨y,hy⟩ := interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr hfull
  by_contra hn
  have hc := convex_convexHull ℝ S
  obtain ⟨f,hf⟩ := geometric_hahn_banach_point_open hc.interior isOpen_interior
    (show (0 : E) ∉ interior (convexHull ℝ S) from fun hz => hn (interior_subset hz))
  simp only [map_zero] at hf
  have fy := hf y hy
  have fn : f.toLinearMap ≠ 0 := by
    intro he
    exact fy.ne' (show f.toLinearMap y = 0 from DFunLike.congr_fun he y)
  obtain ⟨x,hx,hx'⟩ := h f.toLinearMap fn
  change f x < 0 at hx'
  have hp : 0 < f y - f x := by linarith
  have ht : -f x / (f y - f x) ∈ Ioc (0 : ℝ) 1 :=
    ⟨div_pos (by linarith) hp, (div_le_one hp).mpr (by linarith)⟩
  have hpos := hf _ (hc.add_smul_sub_mem_interior (subset_convexHull ℝ S hx) hy ht)
  rw [map_add, _root_.map_smul, map_sub, smul_eq_mul, div_mul_cancel₀ _ hp.ne'] at hpos
  linarith

/-- The integral lies in the actual convex hull, without adjoining limit points. -/
theorem zero_in_hull {g : Ω → E} (hg : Integrable g μ) (h0 : ∫ x, g x ∂μ = 0) :
    (0 : E) ∈ convexHull ℝ (range g) := by
  classical
  letI := FiniteDimensional.complete ℝ E
  let Q := fun n : ℕ => ∃ P : Submodule ℝ E, (∀ᵐ x ∂μ, g x ∈ P) ∧ finrank ℝ P = n
  have hex : ∃ n, Q n := ⟨_, ⊤, Filter.eventually_of_forall fun _ => Submodule.mem_top, rfl⟩
  obtain ⟨P,hP,he⟩ := Nat.find_spec hex
  let S : Set P := {v | (v : E) ∈ range g}
  have hs : S.Nonempty := by
    obtain ⟨x,hx⟩ := hP.exists
    exact ⟨⟨g x,hx⟩, x, rfl⟩
  have hneg (f : P →ₗ[ℝ] ℝ) (hf : f ≠ 0) : ∃ v ∈ S, f v < 0 := by
    by_contra! hn
    obtain ⟨l,hl⟩ := f.exists_extend
    let L := LinearMap.toContinuousLinearMap l
    have hn' : 0 ≤ᵐ[μ] fun x => L (g x) := by
      filter_upwards [hP] with x hx
      have h := hn ⟨g x,hx⟩ ⟨x,rfl⟩
      rw [← hl] at h
      exact h
    have hzero : (fun x => L (g x)) =ᵐ[μ] 0 := by
      apply (integral_eq_zero_iff_of_nonneg_ae hn' (L.integrable_comp hg)).mp
      rw [L.integral_comp_comm hg, h0, map_zero]
    have hsub : P ⊓ LinearMap.ker l < P := by
      refine lt_of_le_not_le inf_le_left ?_
      intro hle
      apply hf
      rw [← hl]
      ext v
      exact (hle v.property).2
    have hp' : ∀ᵐ x ∂μ, g x ∈ P ⊓ LinearMap.ker l := by
      filter_upwards [hP, hzero] with x hx heq
      exact ⟨hx,heq⟩
    have hmin := Nat.find_min' hex (m := finrank ℝ ↥(P ⊓ LinearMap.ker l))
      ⟨_,hp',rfl⟩
    rw [← he] at hmin
    exact (Submodule.finrank_lt_finrank_of_lt hsub).not_le hmin
  have ht : (0:E) ∈ P.subtype '' convexHull ℝ S := ⟨0,surrounds hs hneg,rfl⟩
  rw [LinearMap.image_convexHull] at ht
  exact convexHull_mono (show P.subtype '' S ⊆ range g from by rintro _ ⟨v,hv,rfl⟩; exact hv) ht
end Identification
