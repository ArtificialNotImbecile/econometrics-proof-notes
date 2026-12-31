import Econometrics.BinaryDesign
import Mathlib.Data.Fin.Tuple.Sort

noncomputable section
open MeasureTheory
namespace Identification.Link
variable {L : Link} {T : ℕ} {X : Fin T → ℝ}

theorem permute (hi : L.Identifies X) (e : Equiv.Perm (Fin T)) :
    L.Identifies (X ∘ e) := by
  rw [identifies_iff] at *
  intro b c μ ν _ _ he
  apply hi b c μ ν
  intro y
  have h (r) (ρ : Measure ℝ) : L.law (X ∘ e) r ρ (y ∘ e) = L.law X r ρ y := by
    apply integral_congr_ae
    apply Filter.eventually_of_forall
    intro a
    exact Equiv.prod_comp e (fun i => bern (L.F (a + X i*r)) (y i))
  rw [← h b μ, ← h c ν, he]

theorem add_trial (L : Link) (X : Fin T → ℝ) (x b : ℝ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (y : Outcome T) :
    L.law (Fin.cons x X) b μ (Fin.cons true y) +
    L.law (Fin.cons x X) b μ (Fin.cons false y) = L.law X b μ y := by
  let W : Fin (T+1) → ℝ := Fin.cons x X
  have hint (z) : Integrable (fun a => L.cell W b a z) μ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Outcome (T+1) => ℝ) z).integrable_comp
      ((L.regular W).integrable b id continuous_id μ)
  unfold law
  rw [← integral_add (hint _) (hint _)]
  apply integral_congr_ae
  apply Filter.eventually_of_forall
  intro a
  simp only [cell, Fin.prod_univ_succ, W, Fin.cons_zero, Fin.cons_succ, bern,
    if_true, Bool.false_eq_true, if_false]
  ring

theorem extend (hi : L.Identifies X) (x : ℝ) : L.Identifies (Fin.cons x X) := by
  rw [identifies_iff] at *
  intro b c μ ν _ _ he
  apply hi b c μ ν
  intro y
  rw [← add_trial L X x b, ← add_trial L X x c, he, he]

theorem larger {n : ℕ} (h : L.Possible T) (hle : T ≤ n) : L.Possible n := by
  induction n, hle using Nat.le_induction with
  | base => exact h
  | succ n _ ih =>
    obtain ⟨X,hi⟩ := ih
    exact ⟨_,extend hi 0⟩

theorem sharp {n : ℕ} (lo : ¬ L.Possible n) (hi : L.Possible (n+1)) :
    L.Minimum (n+1) := by
  exact ⟨hi, fun _ h hp => lo (larger hp (by omega))⟩
end Identification.Link
