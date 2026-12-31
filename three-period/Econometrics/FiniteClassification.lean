import Econometrics.Peel

noncomputable section
open Real Set Topology Filter
namespace Identification.Tail
open Link Quad Duo
variable {L : Link} {X : Fin 3 → ℝ} {p q A H x y s : ℝ} {w : Fin 6 → ℝ}

namespace FiniteOdds
open Finset
variable {f a : ℕ → ℝ} {n : ℕ}

structure Expansion (L : Link) (n : ℕ) (f a : ℕ → ℝ) : Prop where
  order : Ordered f (n+1)
  positive : 0 < f 0
  nonzero : ∀ i, i<n+1 → a i ≠ 0
  eqn : ∀ z, L.odds z = total f a (n+1) z

def Chain (n : ℕ) (f a : ℕ → ℝ) : Prop :=
  ∃ C t : ℝ, 0 < C ∧ ∀ i, i<n+1 → f i=(i+1:ℝ)*f 0 ∧ a i*exp (f i*t)=C

theorem Expansion.pos (E : Expansion L n f a) (i) (hi : i<n+1) : 0 < f i := by
  rcases Nat.eq_zero_or_pos i with e|e
  · exact e.symm ▸ E.positive
  exact E.positive.trans (E.order 0 i e hi)

theorem Expansion.ends (E : Expansion L n f a) : Ends L (f 0) (f n) (a 0) (a n) := by
  have l : Tendsto (fun t => L.odds t / exp (f 0*t)) atBot (𝓝 (a 0)) := by
    simp only [E.eqn]; exact bottom E.order
  have r : Tendsto (fun t => L.odds t / exp (f n*t)) atTop (𝓝 (a n)) := by
    simp only [E.eqn]; exact top E.order
  refine ⟨E.positive,E.pos n (by omega),?_,?_,l,r⟩
  · exact lt_of_le_of_ne (ge_of_tendsto l (eventually_of_forall fun t =>
      (div_pos (L.odds_pos t) (exp_pos _)).le)) (E.nonzero 0 (by omega)).symm
  · exact lt_of_le_of_ne (ge_of_tendsto r (eventually_of_forall fun t =>
      (div_pos (L.odds_pos t) (exp_pos _)).le)) (E.nonzero n (by omega)).symm

theorem Expansion.shift (E : Expansion L n f a) (z t : ℝ) :
    total f (fun i => a i*exp (f i*t)) (n+1) z = L.odds (z+t) := by
  rw [E.eqn]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_add,exp_add]; ring

theorem Expansion.chain (E : Expansion L n f a) (S : Shape L (f 0) (f n)) : Chain n f a := by
  refine ⟨S.C,S.t,S.hc,?_⟩
  apply (peel (a := fun i => a i*exp (f i*S.t)) S.hp S.hc E.pos
    (fun i hi => mul_ne_zero (E.nonzero i hi) (exp_pos _).ne') E.order (q := f n) ?_).2
  intro z
  rw [E.shift,S.eqn,add_sub_cancel_right]
  by_cases hz : z = 0
  · simp [hz]
  rw [ratio_eq S.hp S.hq hz,neg_mul,mul_assoc,div_mul_cancel₀]
  exact sub_ne_zero.mpr (Ne.symm fun e =>
    (neg_ne_zero.mpr (mul_ne_zero S.hp.ne' hz)) (exp_injective (e.trans exp_zero.symm)))

theorem Expansion.shape (E : Expansion L n f a) (h : Chain n f a) :
    Nonempty (Shape L (f 0) (f n)) := by
  obtain ⟨C,t,hc,h⟩ := h
  have ht := telescope (a := fun i => a i*exp (f i*t)) h
  have hq := E.pos n (by omega)
  refine ⟨⟨C,t,E.positive,hq,hc,fill_point (cont_odds L)
    (continuous_const.mul ((ratio_cont _ _).comp (continuous_id.sub continuous_const))) t ?_⟩⟩
  intro z hz
  have k := ht (z-t)
  rw [E.shift,sub_add_cancel,Nat.cast_succ,← (h n (by omega)).1,neg_mul] at k
  change L.odds z = C*ratio (f 0) (f n) (z-t)
  rw [ratio_eq E.positive hq (sub_ne_zero.mpr hz),← mul_div_assoc,eq_div_iff]
  · exact k
  exact sub_ne_zero.mpr (Ne.symm fun e =>
    (neg_ne_zero.mpr (mul_ne_zero E.positive.ne' (sub_ne_zero.mpr hz)))
      (exp_injective (e.trans exp_zero.symm)))

/-- Here n+1 is the number of terms, with n positive. Interior coefficients may be signed. -/
theorem signed_three (E : Expansion L n f a) (hn : 0 < n) :
    L.Identifies X ↔ Function.Injective X ∧ Chain n f a := by
  rw [identifies_iff_shape E.ends (E.order 0 n hn (by omega)).ne]
  exact and_congr_right fun _ => ⟨fun ⟨S⟩ => E.chain S,E.shape⟩

theorem signed_minimum (E : Expansion L n f a) (hn : 0 < n) :
    L.Minimum 3 ↔ Chain n f a := by
  rw [minimum_iff_shape E.ends (E.order 0 n hn (by omega)).ne]
  exact ⟨fun ⟨S⟩ => E.chain S,E.shape⟩
end FiniteOdds

end Identification.Tail
