import Econometrics.BinaryDesign

/-! A necessary separation principle on distinct *mixed* paths. Both
constant paths drop out because both models approach the same two vertices. -/
noncomputable section
open MeasureTheory Filter Finset
open scoped Topology
namespace Identification
variable {Y I : Type} [Fintype Y] [Nonempty Y] [Fintype I] {f : ℝ → ℝ → Y → ℝ}

def pairing (w v : I → ℝ) := ∑ i, w i * v i

theorem functional (l : (I → ℝ) →ₗ[ℝ] ℝ) :
    ∃ w : I → ℝ, ∀ v, l v = pairing w v := by
  classical
  refine ⟨fun i => l (Pi.single i 1), ?_⟩
  intro v
  have he : (∑ i, v i • (Pi.single i 1 : I → ℝ)) = v := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    _ = l (∑ i, v i • (Pi.single i 1 : I → ℝ)) := congrArg l he.symm
    _ = _ := by simp only [pairing, map_sum, _root_.map_smul, smul_eq_mul, mul_comm]

/-- Any selection of representatives covering all cells except one is
enough for the necessary weak separator. -/
theorem projected_separator (hf : Regular f) (hi : Identified f)
    (pick : I → Y) (omit : Y) (cover : ∀ y, y ≠ omit → ∃ i, ∀ b a, f b a y = f b a (pick i))
    {b c : ℝ} (hbc : b ≠ c) :
    ∃ w : I → ℝ, w ≠ 0 ∧ ∀ a t,
      pairing w (f b a ∘ pick) ≤ pairing w (f c t ∘ pick) := by
  classical
  let g := fun x : ℝ × ℝ => difference f c b x ∘ pick
  have hn : (0 : I → ℝ) ∉ convexHull ℝ (Set.range g) := by
    intro h
    obtain ⟨J,hJ,z,w,hz,_,hp,hw,h0⟩ := eq_pos_convex_span_of_mem_convexHull h
    have hv (j : J) := hz (Set.mem_range_self j)
    choose x hx using hv
    let D := ∑ j, w j • difference f c b (x j)
    have ho (y) (hy : y ≠ omit) : D y = 0 := by
      obtain ⟨i,hi'⟩ := cover y hy
      calc
        _ = ∑ j, w j * z j i := by
          simp only [D, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          apply sum_congr rfl
          intro j _
          rw [← hx]
          simp only [g, Function.comp_apply, difference, Pi.sub_apply]
          rw [hi' c, hi' b]
        _ = 0 := by simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
            using congrFun h0 i
    have hm : ∑ y, D y = 0 := by
      simp only [D, Finset.sum_apply, Pi.smul_apply, difference, Pi.sub_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, Finset.sum_sub_distrib, hf.mass, sub_self, mul_zero,
        Finset.sum_const_zero]
    rw [Finset.sum_eq_single_of_mem omit (mem_univ _) (fun y _ => ho y)] at hm
    apply hbc.symm
    apply collision hf x w hp hw _ hi
    ext y
    by_cases hy : y = omit
    · subst y; exact hm
    · exact ho y hy
  have he : ∃ l : (I → ℝ) →ₗ[ℝ] ℝ, l ≠ 0 ∧ ∀ x, 0 ≤ l (g x) := by
    by_contra! h
    apply hn
    apply surrounds (Set.range_nonempty g)
    intro l hl
    obtain ⟨x,hx⟩ := h l hl
    exact ⟨_, Set.mem_range_self x, hx⟩
  obtain ⟨l,hl,hg⟩ := he
  obtain ⟨w,hw⟩ := functional l
  refine ⟨w, ?_, ?_⟩
  · intro h
    apply hl
    ext v
    simp [hw, h, pairing]
  · intro a t
    have h := hg (t,a)
    change 0 ≤ l (f c t ∘ pick - f b a ∘ pick) at h
    rw [map_sub, hw, hw] at h
    exact sub_nonneg.mp h

namespace Link
variable {T : ℕ} {L : Link} {X : Fin T → ℝ}
def emptyPath (T : ℕ) : Outcome T := fun _ => false
def fullPath (T : ℕ) : Outcome T := fun _ => true

theorem edge_limit (L : Link) (X : Fin T → ℝ) (b : ℝ) (y : Outcome T)
    (p : ℝ) {l : Filter ℝ} (hl : l = atBot ∨ l = atTop)
    (hf : Tendsto L.F l (𝓝 p)) :
    Tendsto (fun a => L.cell X b a y) l (𝓝 (∏ i, bern p (y i))) := by
  apply tendsto_finset_prod
  intro i _
  have h : Tendsto (fun a : ℝ => a + X i*b) l l := by
    rcases hl with rfl|rfl
    · exact tendsto_atBot_add_const_right _ _ tendsto_id
    · exact tendsto_atTop_add_const_right _ _ tendsto_id
  unfold bern
  split_ifs
  · exact hf.comp h
  · exact tendsto_const_nhds.sub (hf.comp h)

theorem edge_left (L : Link) (X : Fin T → ℝ) (b : ℝ) {y : Outcome T}
    (hy : y ≠ emptyPath T) : Tendsto (fun a => L.cell X b a y) atBot (𝓝 0) := by
  have h := L.edge_limit X b y 0 (Or.inl rfl) L.left
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
  have he : bern 0 (y i) = 0 := by
    simp only [emptyPath] at hi
    cases hh : y i <;> simp [bern, hh] at *
  rwa [Finset.prod_eq_zero (mem_univ i) he] at h

theorem edge_right (L : Link) (X : Fin T → ℝ) (b : ℝ) {y : Outcome T}
    (hy : y ≠ fullPath T) : Tendsto (fun a => L.cell X b a y) atTop (𝓝 0) := by
  have h := L.edge_limit X b y 1 (Or.inr rfl) L.right
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
  have he : bern 1 (y i) = 0 := by
    simp only [fullPath] at hi
    cases hh : y i <;> simp [bern, hh] at *
  rwa [Finset.prod_eq_zero (mem_univ i) he] at h

structure Mixed (L : Link) (X : Fin T → ℝ) (pick : I → Outcome T) : Prop where
  some : ∀ i, pick i ≠ emptyPath T
  notAll : ∀ i, pick i ≠ fullPath T
  cover : ∀ y, y ≠ emptyPath T → y ≠ fullPath T →
    ∃ i, ∀ b a, L.cell X b a y = L.cell X b a (pick i)

theorem mixed_separator [NeZero T] {pick : I → Outcome T} (hm : Mixed L X pick)
    (hi : L.Identifies X) {b c : ℝ} (hbc : b ≠ c) :
    ∃ w : I → ℝ, ‖w‖ = 1 ∧
    (∀ a, pairing w (L.cell X b a ∘ pick) ≤ 0) ∧
    (∀ a, 0 ≤ pairing w (L.cell X c a ∘ pick)) := by
  let p : Option I → Outcome T := fun u => u.elim (fullPath T) pick
  have hp : ∀ y, y ≠ emptyPath T → ∃ i, ∀ r a, L.cell X r a y = L.cell X r a (p i) := by
    intro y hy
    by_cases h : y = fullPath T
    · exact ⟨none, by subst y; intros; rfl⟩
    obtain ⟨i,he⟩ := hm.cover y hy h
    exact ⟨some i,he⟩
  obtain ⟨u, hu, hsep⟩ := projected_separator (L.regular X) hi p _ hp hbc
  let S := fun r a => pairing u (L.cell X r a ∘ p)
  have hl (r) : Tendsto (S r) atBot (𝓝 0) := by
    have h (i : Option I) (_ : i ∈ univ) := tendsto_const_nhds (x := u i) |>.mul
      (L.edge_left X r (y := p i) (by
        cases i with
        | some i => exact hm.some i
        | none => intro h; exact (show true ≠ false by decide) (congrFun h 0)))
    simpa only [mul_zero, sum_const_zero] using tendsto_finset_sum univ h
  have hr (r) : Tendsto (S r) atTop (𝓝 (u none)) := by
    have h₁ : Tendsto (fun a => L.cell X r a (p none)) atTop (𝓝 1) := by
      simpa [p,fullPath,bern] using L.edge_limit X r (fullPath T) 1 (Or.inr rfl) L.right
    have h₂ (i : I) (_ : i ∈ univ) := tendsto_const_nhds (x := u (some i)) |>.mul
      (L.edge_right X r (hm.notAll i))
    simp only [S, pairing, Fintype.sum_option, Function.comp_apply]
    simpa only [mul_one,mul_zero,sum_const_zero, add_zero] using
      ((tendsto_const_nhds (x := u none)).mul h₁).add (tendsto_finset_sum univ h₂)
  have hn (a) : S b a ≤ 0 := ge_of_tendsto (hl c) (eventually_of_forall (hsep a))
  have hz (a) : 0 ≤ S c a := le_of_tendsto (hl b) (eventually_of_forall (fun x => hsep x a))
  have hnone : u none = 0 := le_antisymm (le_of_tendsto (hr b) (eventually_of_forall hn))
    (ge_of_tendsto (hr c) (eventually_of_forall hz))
  let v := u ∘ some
  have hv : v ≠ 0 := by
    intro h; apply hu; ext j
    cases j with
    | none => exact hnone
    | some j => exact congrFun h j
  have he (r a : ℝ) : pairing (‖v‖⁻¹ • v) (L.cell X r a ∘ pick) = ‖v‖⁻¹ * S r a := by
    simp only [S, pairing, Fintype.sum_option, Function.comp_apply, hnone, zero_mul, zero_add,
      v, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    rfl
  refine ⟨‖v‖⁻¹ • v, by rw [norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_cancel (norm_ne_zero_iff.mpr hv)], ?_, ?_⟩
  · intro a; rw [he]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (hn a)
  · intro a; rw [he]; exact mul_nonneg (by positivity) (hz a)

theorem pair_limit {u v : ℕ → I → ℝ} {w f : I → ℝ}
    (hu : Tendsto u atTop (𝓝 w)) (hv : ∀ i, Tendsto (fun n => v n i) atTop (𝓝 (f i))) :
    Tendsto (fun n => pairing (u n) (v n)) atTop (𝓝 (pairing w f)) :=
  tendsto_finset_sum _ fun i _ => ((tendsto_pi_nhds.mp hu) i).mul (hv i)

/-- A limiting separator at b is a signed moment. Its orientation also
restricts derivatives of every differentiable tail of the curve. -/
structure Tangent {I : Type} [Fintype I] (L : Link) (X : Fin T → ℝ)
    (pick : I → Outcome T) (b : ℝ) (w : I → ℝ) : Prop where
  unit : ‖w‖ = 1
  vanish : ∀ a, pairing w (L.cell X b a ∘ pick) = 0
  sign : ∀ (g : ℝ → I → ℝ) (v : I → ℝ),
    (∀ i, HasDerivAt (fun t => g t i) (v i) b) →
    (∀ t u, (∀ a, 0 ≤ pairing u (L.cell X t a ∘ pick)) → 0 ≤ pairing u (g t)) →
    0 ≤ pairing w v

theorem tangent [NeZero T] {pick : I → Outcome T} (hm : Mixed L X pick)
    (hi : L.Identifies X) (b : ℝ) : ∃ w, Tangent L X pick b w := by
  obtain ⟨t,_,ht,ht0⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose u hu hneg hpos using fun n => mixed_separator hm hi
    (show b ≠ b + t n from (lt_add_of_pos_right b (ht n)).ne)
  have hu' (n) : u n ∈ Metric.sphere 0 1 := by
    rw [Metric.mem_sphere, dist_zero_right, hu]
  obtain ⟨w,hw,φ,hφ,htw⟩ := (isCompact_sphere (0 : I → ℝ) 1).tendsto_subseq hu'
  rw [Metric.mem_sphere, dist_zero_right] at hw
  have ht' := ht0.comp hφ.tendsto_atTop
  have htr : Tendsto (t ∘ φ) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht',eventually_of_forall fun n => ht (φ n)⟩
  have hb : Tendsto (fun n => b + t (φ n)) atTop (𝓝 b) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := b)).add ht'
  refine ⟨w,hw,?_,?_⟩
  · intro a
    have hc (i : I) : Continuous (fun r => L.cell X r a (pick i)) := by
      apply continuous_finset_prod
      intro j _
      unfold bern
      split_ifs
      · exact L.cont.comp (by fun_prop)
      · exact continuous_const.sub (L.cont.comp (by fun_prop))
    apply le_antisymm
    · apply le_of_tendsto (pair_limit (v := fun _ => L.cell X b a ∘ pick) htw
        (fun _ => tendsto_const_nhds))
      exact eventually_of_forall (fun n => hneg (φ n) a)
    · apply ge_of_tendsto (pair_limit (v := fun n => L.cell X (b + t (φ n)) a ∘ pick)
        htw (fun i => (hc i).continuousAt.tendsto.comp hb))
      exact eventually_of_forall (fun n => hpos (φ n) a)
  · intro g v hd hsign
    let D := fun (n : ℕ) (i : I) => (t (φ n))⁻¹ * (g (b + t (φ n)) i - g b i)
    have hD (i) : Tendsto (fun n => D n i) atTop (𝓝 (v i)) :=
      (hd i).tendsto_slope_zero_right.comp htr
    apply ge_of_tendsto (pair_limit (v := D) htw hD)
    apply eventually_of_forall
    intro n
    have cn : pairing (u (φ n)) (g b) ≤ 0 := by
      have H := hsign b (-u (φ n)) (by
        intro a
        simpa only [pairing, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_nonneg]
          using hneg (φ n) a)
      simpa only [pairing, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_nonneg] using H
    have cp := hsign _ _ (hpos (φ n))
    have hp := mul_nonneg (inv_pos.mpr (ht (φ n))).le (sub_nonneg.mpr (cn.trans cp))
    simp only [pairing, ← Finset.sum_sub_distrib, Finset.mul_sum] at hp
    simp only [pairing, D, Function.comp_apply]
    convert hp using 1
    exact Finset.sum_congr rfl (fun i _ => by ring)

end Link
end Identification
