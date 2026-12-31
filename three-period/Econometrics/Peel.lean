import Econometrics.Examples

noncomputable section
open Real Set Topology Filter
namespace Identification.Tail
open Link Quad Duo
variable {L : Link} {X : Fin 3 → ℝ} {p q A H x y s : ℝ} {w : Fin 6 → ℝ}

namespace FiniteOdds
open Finset
variable {n : ℕ} {f a : ℕ → ℝ} {C : ℝ}

def total (f a : ℕ → ℝ) (n : ℕ) (z : ℝ) := ∑ i ∈ Finset.range n, a i*exp (f i*z)
def Ordered (f : ℕ → ℝ) (n : ℕ) := ∀ i j, i < j → j < n → f i < f j

theorem lead {l : Filter ℝ} {j : ℕ} (hj : j<n)
    (h : ∀ i, i<n → i ≠ j → Tendsto (fun t => exp ((f i-f j)*t)) l (𝓝 0)) :
    Tendsto (fun t => total f a n t/exp (f j*t)) l (𝓝 (a j)) := by
  have k (i) (hi : i ∈ Finset.range n) :
      Tendsto (fun t => a i*exp (f i*t)/exp (f j*t)) l (𝓝 (if i=j then a j else 0)) := by
    by_cases e : i=j
    · subst i
      simp only [if_true,mul_div_cancel_right₀ _ (exp_pos _).ne']
      exact tendsto_const_nhds
    rw [if_neg e]
    simpa only [sub_mul,exp_sub,mul_zero,← mul_div_assoc] using
      (h i (mem_range.mp hi) e).const_mul (a i)
  simpa only [total,Finset.sum_div,sum_ite_eq',Finset.mem_range,if_pos hj] using
    tendsto_finset_sum (Finset.range n) k

theorem top (h : Ordered f (n+1)) :
    Tendsto (fun t => total f a (n+1) t/exp (f n*t)) atTop (𝓝 (a n)) :=
  lead (Nat.lt_succ_self _) (fun i hi he =>
    small_exp (sub_neg.mpr (h i n (by omega) (by omega))))

theorem bottom (h : Ordered f (n+1)) :
    Tendsto (fun t => total f a (n+1) t/exp (f 0*t)) atBot (𝓝 (a 0)) :=
  lead (Nat.zero_lt_succ _) (fun i hi he =>
    left_small (sub_pos.mpr (h 0 i (by omega) hi)))

theorem last_term (hp : 0 < p) (hc : 0 < C) (hf : 0 < f n) (ha : a n ≠ 0)
    (h : Ordered f (n+1))
    (e : ∀ z, total f a (n+1) z*(1-exp (-p*z)) = C*(exp (q*z)-1)) :
    q=f n ∧ a n=C := by
  have ht := (top (a := a) h).mul ((small_exp (neg_lt_zero.mpr hp)).const_sub 1)
  simp only [sub_zero,mul_one] at ht
  have hc' := small_exp (neg_lt_zero.mpr hf)
  have k : Tendsto (fun z => C*exp ((q-f n)*z)) atTop (𝓝 (a n)) := by
    have k' := ht.add (hc'.const_mul C)
    simp only [mul_zero,add_zero] at k'
    apply k'.congr'
    refine eventually_of_forall fun t => ?_
    simp only [sub_mul,exp_sub,neg_mul,exp_neg]
    field_simp
    have he := e t
    rw [neg_mul,exp_neg] at he
    field_simp at he
    linear_combination exp (f n*t)^2*he
  rcases lt_trichotomy q (f n) with hh|hh|hh
  · have := tendsto_nhds_unique k ((small_exp (sub_neg.mpr hh)).const_mul C)
    exact (ha (by simpa using this)).elim
  · rw [hh] at k
    simp only [sub_self,zero_mul,exp_zero,mul_one] at k
    exact ⟨hh,tendsto_nhds_unique k tendsto_const_nhds⟩
  · have k' := k.mul (small_exp (sub_neg.mpr hh))
    have h0 : Tendsto (fun _ : ℝ => C) atTop (𝓝 0) := by
      rw [mul_zero] at k'
      apply k'.congr'
      refine eventually_of_forall fun z => ?_
      dsimp only
      rw [mul_assoc,← exp_add,show (q-f n)*z+(f n-q)*z=0 by ring,exp_zero,mul_one]
    exact (hc.ne' (tendsto_nhds_unique (tendsto_const_nhds (x := C)) h0)).elim

theorem peel (hp : 0 < p) (hc : 0 < C) (hf : ∀ i, i<n → 0 < f i)
    (ha : ∀ i, i<n → a i ≠ 0) (h : Ordered f n)
    (e : ∀ z, total f a n z*(1-exp (-p*z)) = C*(exp (q*z)-1)) :
    q=n*p ∧ ∀ i, i<n → f i=(i+1:ℝ)*p ∧ a i=C := by
  induction n generalizing q with
  | zero =>
    have h0 := e 1
    simp [total,hc.ne'] at h0
    have he : q = 0 := by
      apply exp_injective
      rw [exp_zero]
      linarith
    exact ⟨by simp [he], fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ n ih =>
    obtain ⟨hq,hw⟩ := last_term hp hc (hf n (by omega)) (ha n (by omega)) h e
    have he (z) : total f a n z*(1-exp (-p*z))=C*(exp ((q-p)*z)-1) := by
      have k := e z
      unfold total at k ⊢
      rw [sum_range_succ,hw,← hq] at k
      rw [show (q-p)*z=q*z+ -p*z by ring,exp_add]
      linear_combination k
    obtain ⟨hk,hh⟩ := ih (fun i hi => hf i (by omega)) (fun i hi => ha i (by omega))
      (fun i j hij hj => h i j hij (by omega)) he
    constructor
    · push_cast; linarith
    intro i hi
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with h'|h'
    · subst i
      exact ⟨by linarith,hw⟩
    exact hh i h'

theorem telescope (h : ∀ i, i<n → f i=(i+1:ℝ)*p ∧ a i=C) (z : ℝ) :
    total f a n z*(1-exp (-p*z)) = C*(exp ((n*p)*z)-1) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have k := ih fun i hi => h i (by omega)
    obtain ⟨e,u⟩ := h n (by omega)
    unfold total at k ⊢
    rw [sum_range_succ,e,u,Nat.cast_succ]
    have he : exp (((n:ℝ)+1)*p*z)*exp (-p*z)=exp (n*p*z) := by
      rw [← exp_add];congr 1;ring
    linear_combination k - C*he
end FiniteOdds

end Identification.Tail
