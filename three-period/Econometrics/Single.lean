import Econometrics.Two
import Econometrics.Rational

/-! An arithmetic progression of 2m observations for odds with m positive
distinct frequencies. The nonzero amplitudes need not all be positive. -/
noncomputable section
open Real MeasureTheory Finset
namespace Identification.Link

variable {L : Link} {T n : ℕ} {X : Fin T → ℝ}

def grid (T : ℕ) : Fin T → ℝ := fun i => (i.val:ℝ)
def single (i : Fin T) : Outcome T := fun j => decide (i = j)

theorem empty_pos (L : Link) (X : Fin T → ℝ) (b a : ℝ) :
    0 < L.cell X b a (emptyPath T) :=
  prod_pos (fun _ _ => sub_pos.mpr (L.hi _))

theorem single_odds (L : Link) (X : Fin T → ℝ) (b a : ℝ) (i : Fin T) :
    L.cell X b a (single i) = L.cell X b a (emptyPath T) * L.odds (a + X i*b) := by
  unfold cell
  rw [← prod_erase_mul _ _ (mem_univ i), ← prod_erase_mul univ
      (fun j => bern (L.F (a + X j*b)) (emptyPath T j)) (mem_univ i), mul_assoc]
  congr 1
  · apply prod_congr rfl
    intro j hj
    simp [single,emptyPath,Ne.symm (mem_erase.mp hj).1]
  · simp [single,bern,emptyPath,odds]
    rw [mul_div_cancel₀ _ (sub_pos.mpr (L.hi _)).ne']

structure Spectrum (L : Link) (n : ℕ) where
  pos : 0 < n
  freq : Fin n → ℝ
  amp : Fin n → ℝ
  ne : ∀ i, amp i ≠ 0
  inc : ∀ i, 0 < freq i
  inj : Function.Injective freq
  eqn : ∀ z, L.odds z = ∑ i, amp i * exp (freq i * z)

namespace Spectrum
variable (E : Spectrum L n)
def z (b : ℝ) (i : Fin n) := exp (E.freq i * b)
def mix {k : ℕ} (T : ℕ) (b : ℝ) (x w : Fin k → ℝ) (i : Fin n) :=
  E.amp i * ∑ j, w j * L.cell (grid T) b (x j) (emptyPath T) * exp (E.freq i * x j)

theorem mix_ne {k : ℕ} (T : ℕ) (b : ℝ) (x w : Fin k → ℝ) (hp : ∀ j, 0 < w j)
    (hs : ∑ j, w j = 1) (i : Fin n) : E.mix T b x w i ≠ 0 := by
  have hn : (univ : Finset (Fin k)).Nonempty := by
    by_contra h
    simp [Finset.not_nonempty_iff_eq_empty.mp h] at hs
  apply mul_ne_zero (E.ne i)
  exact (sum_pos (fun j _ => mul_pos (mul_pos (hp j) (L.empty_pos _ _ _)) (exp_pos _)) hn).ne'

theorem moment {k : ℕ} (b : ℝ) (x w : Fin k → ℝ) (l : Fin T) :
    (∑ j, w j * L.cell (grid T) b (x j) (single l)) =
    ∑ i, E.mix T b x w i * E.z b i ^ l.val := by
  simp only [single_odds, E.eqn, grid, mul_add, exp_add,
    show ∀ p : ℝ, p * ((l.val:ℝ) * b) = l.val * (p*b) by intros; ring, exp_nat_mul]
  simp only [mix,z,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intros
  ring

theorem unique (E : Spectrum L n) {b c : ℝ} (h : |c| ≤ |b|)
    (hbc : b ≠ c) (A B : Fin n → ℝ) (ha : ∀ i, A i ≠ 0)
    (hm : ∀ l : Fin (2*n), ∑ i, A i * E.z b i ^ l.val = ∑ i, B i * E.z c i ^ l.val) :
    False := by
  letI : Nonempty (Fin n) := ⟨⟨0,E.pos⟩⟩
  have hb : b ≠ 0 := by
    intro e
    rw [e,abs_zero,abs_nonpos_iff] at h
    exact hbc (e.trans h.symm)
  obtain ⟨j,_,hmax⟩ := univ.exists_max_image E.freq univ_nonempty
  have hj (i) : E.freq i * c ≠ E.freq j * b := by
    intro he
    have hv : E.freq i = E.freq j := by
      by_contra heq
      have ht := mul_lt_mul_of_pos_right (lt_of_le_of_ne (hmax i (mem_univ _)) heq)
        (abs_pos.mpr hb)
      have hd := congrArg abs he
      rw [abs_mul,abs_mul,abs_of_pos (E.inc _),abs_of_pos (E.inc _)] at hd
      exact (lt_of_le_of_lt (mul_le_mul_of_nonneg_left h (E.inc i).le) ht).ne hd
    rw [hv] at he
    exact hbc (mul_left_cancel₀ (E.inc j).ne' he.symm)
  let D := Sum.elim (E.z b) (E.z c)
  let C := Sum.elim A (-B)
  apply ha j
  apply RationalPanel.isolate univ D C (Sum.inl j) (mem_univ _)
  · rintro (i|i) _ _ he
    · exact congrArg Sum.inl (E.inj (mul_right_cancel₀ hb (exp_injective he)))
    · exact (hj i (exp_injective he)).elim
  · intro m hlt
    simp only [card_univ,Fintype.card_sum,Fintype.card_fin] at hlt
    have e := hm ⟨m, by omega⟩
    simp only [Fintype.sum_sum_type,C,D,Sum.elim_inl,Sum.elim_inr,Pi.neg_apply,
      neg_mul,sum_neg_distrib,← sub_eq_add_neg,sub_eq_zero]
    exact e

theorem sufficient (E : Spectrum L n) : L.Identifies (grid (2*n)) := by
  intro b c μ ν _ _ he
  obtain ⟨k,_,x,h⟩ := finite_witness (L.regular _) he
  let w := weights (difference (L.cell (grid (2*n))) b c ∘ x)
  obtain ⟨_,hp,hs,hz⟩ := h
  let r := fun i => (x i).1
  let t := fun i => (x i).2
  let A := E.mix (2*n) b r w
  let B := E.mix (2*n) c t w
  have ha : ∀ i, A i ≠ 0 := E.mix_ne _ _ r w hp hs
  have hB : ∀ i, B i ≠ 0 := E.mix_ne _ _ t w hp hs
  have hm (l : Fin (2*n)) : ∑ i, A i * E.z b i ^ l.val = ∑ i, B i * E.z c i ^ l.val := by
    dsimp only [A,B]
    rw [← moment,← moment]
    have hv := congrFun hz (single l)
    simp only [Function.comp_apply,difference,Finset.sum_apply,Pi.smul_apply,Pi.sub_apply,
      smul_eq_mul,Pi.zero_apply,mul_sub,sum_sub_distrib,sub_eq_zero] at hv
    exact hv
  by_contra hne
  rcases le_total |c| |b| with h|h
  · exact E.unique h hne A B ha hm
  · exact E.unique h (Ne.symm hne) B A hB (fun i => (hm i).symm)
end Spectrum
end Identification.Link
