import Econometrics.Equal

noncomputable section
open Real Set Topology Filter
namespace Identification.Tail
open Link Quad Duo
variable {L : Link} {X : Fin 3 → ℝ} {p q A H x y s : ℝ} {w : Fin 6 → ℝ}

/-- At least two distinct covariates. -/
def Varies (X : Fin 3 → ℝ) : Prop := X 0 ≠ X 1 ∨ X 1 ≠ X 2

theorem logit_design (h : L.Logistic) : L.Identifies X ↔ Varies X := by
  constructor
  · intro hi
    by_contra hv
    simp only [Varies,not_or,not_not] at hv
    exact L.constant_fails X (X 1) (by intro i; fin_cases i <;> simp [hv.1,hv.2]) hi
  have step (Y : Fin 3 → ℝ) (he : Y 1 ≠ Y 2) : L.Identifies Y := by
    have hy : Y = Fin.cons (Y 0) ![Y 1,Y 2] := by ext i; fin_cases i <;> rfl
    rw [hy]
    exact extend (L.pair_of_logistic h he) _
  rintro (he|he)
  · let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
    have hh := step (X ∘ σ) (show X 1 ≠ X 0 from Ne.symm he)
    have e : (X ∘ σ) ∘ σ.symm = X := by ext i; simp
    exact e ▸ permute hh σ.symm
  · exact step X he

/-- Complete fixed-design classification for exponential odds tails. -/
theorem three_period_iff (T : Ends L p q A H) :
    L.Identifies X ↔ (L.Logistic ∧ Varies X) ∨
      (p ≠ q ∧ Function.Injective X ∧ Nonempty (Shape L p q)) := by
  constructor
  · intro h
    by_cases e : p = q
    · subst q
      have lg := equal_logistic T h
      exact Or.inl ⟨lg,(logit_design lg).mp h⟩
    exact Or.inr ⟨e,(identifies_iff_shape T e).mp h⟩
  · rintro (⟨lg,v⟩|⟨_,hx,⟨S⟩⟩)
    · exact (logit_design lg).mpr v
    exact S.all_sites hx

/-- Minimum counts periods over every real scalar design, including repetitions. -/
theorem minimum_three_iff (T : Ends L p q A H) :
    L.Minimum 3 ↔ p ≠ q ∧ Nonempty (Shape L p q) := by
  constructor
  · intro h
    obtain ⟨X,hX⟩ := h.1
    rcases (three_period_iff T).mp hX with ⟨lg,_⟩|⟨e,_,s⟩
    · exact (h.2 2 (by decide) ((L.minimum_two_iff.mpr lg).1)).elim
    exact ⟨e,s⟩
  · rintro ⟨e,⟨S⟩⟩
    exact three_minimum S T e

theorem no_short_design (T : Ends L p q A H) (hl : ¬ L.Logistic)
    (hs : ¬ (p ≠ q ∧ Nonempty (Shape L p q))) :
    ∀ n, n ≤ 3 → ¬ L.Possible n := by
  intro n hn h
  obtain ⟨X,hX⟩ := larger h hn
  rcases (three_period_iff T).mp hX with ⟨lg,_⟩|⟨e,_,s⟩
  · exact hl lg
  exact hs ⟨e,s⟩

end Identification.Tail
