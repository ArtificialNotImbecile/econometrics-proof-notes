import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Identification for a known rational function of the exponentiated
index. Only one frequency needs to be isolated at a time. -/
noncomputable section
open Finset
namespace RationalPanel

/-- Kill all other bases by successive forward differences. Repeated bases
are allowed as long as no other nonzero coefficient uses the target base. -/
theorem isolate {J : Type} (S : Finset J) (w c : J → ℝ) (j : J) (hj : j ∈ S)
    (uniq : ∀ k ∈ S, c k ≠ 0 → w k = w j → k = j)
    (zeros : ∀ i : ℕ, i < S.card → ∑ k ∈ S, c k * w k ^ i = 0) : c j = 0 := by
  classical
  induction S using Finset.strongInductionOn generalizing c with
  | _ S ih =>
    by_cases hn : ∃ a ∈ S, a ≠ j
    · obtain ⟨a, haS, he⟩ := hn
      let U := S.erase a
      have ha : a ∉ U := Finset.not_mem_erase _ _
      have hj' : j ∈ U := Finset.mem_erase.mpr ⟨Ne.symm he, hj⟩
      have ih' := ih U (Finset.erase_ssubset haS)
      have eq : S = insert a U := (Finset.insert_erase haS).symm
      rw [eq] at zeros uniq
      by_cases hc : c a = 0
      · apply ih' c hj' (fun k hk => uniq k (mem_insert_of_mem hk))
        intro i hi
        have hz := zeros i (by rw [card_insert_of_not_mem ha]; omega)
        simpa only [sum_insert ha, hc, zero_mul, zero_add] using hz
      · have hne : w j - w a ≠ 0 :=
          sub_ne_zero.mpr (fun e => he (uniq a (mem_insert_self _ _) hc e.symm))
        let c' : J → ℝ := fun k => c k * (w k - w a)
        have h' : c' j = 0 := by
          apply ih' c' hj'
          · intro k hk hk'
            exact uniq k (mem_insert_of_mem hk) (left_ne_zero_of_mul hk')
          · intro i hi
            have h0 := zeros i (by rw [card_insert_of_not_mem ha]; omega)
            have h1 := zeros (i+1) (by rw [card_insert_of_not_mem ha]; omega)
            rw [sum_insert ha] at h0 h1
            calc
              _ = (∑ k ∈ U, c k * w k ^ (i+1)) - (∑ k ∈ U, c k * w k ^ i) * w a := by
                rw [sum_mul, ← sum_sub_distrib]
                exact sum_congr rfl (fun k _ => by dsimp [c']; rw [pow_succ]; ring)
              _ = 0 := by rw [pow_succ] at h1; linear_combination h1 - w a * h0
        exact (mul_eq_zero.mp h').resolve_right hne
    · push_neg at hn
      have eq : S = {j} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hj,hn⟩
      rw [eq] at zeros
      simpa using zeros 0 (by simp)

def poly (d : ℕ) (A : ℕ → ℝ) (z : ℝ) := ∑ a ∈ range (d+1), A a * z^a

/-- Success and failure numerators A and B. No coefficient sign condition.
m is the lowest exponent of A, n is the highest exponent of B. -/
structure Link (d : ℕ) where
  A : ℕ → ℝ
  B : ℕ → ℝ
  m : ℕ
  n : ℕ
  hm : 0 < m
  md : m ≤ d
  nd : n < d
  Am : A m ≠ 0
  Ad : A d ≠ 0
  B0 : B 0 ≠ 0
  Bn : B n ≠ 0
  low : ∀ a, a < m → A a = 0
  high : ∀ b, n < b → B b = 0
  posA : ∀ z, 0 < z → 0 < poly d A z
  posB : ∀ z, 0 < z → 0 < poly d B z
  mono : StrictMonoOn (fun z => poly d A z / (poly d A z + poly d B z)) (Set.Ioi 0)

variable {d : ℕ}
namespace Link
variable (L : Link d)

def total (z : ℝ) := poly d L.A z + poly d L.B z
def p (z : ℝ) := poly d L.A z / L.total z
def cross (a b : ℕ) := L.B a * L.A b - L.A a * L.B b

theorem total_pos {x : ℝ} (hx : 0 < x) : 0 < L.total x :=
  add_pos (L.posA _ hx) (L.posB _ hx)

theorem lower : L.cross L.m 0 ≠ 0 := by
  simp [cross, L.low 0 L.hm, L.Am, L.B0]

theorem upper : L.cross L.n d ≠ 0 := by
  simp [cross, L.high d L.nd, L.Bn, L.Ad]

theorem shape {a b : ℕ} (hz : L.cross a b ≠ 0) :
    (L.m ≤ a ∨ L.m ≤ b) ∧ (a ≤ L.n ∨ b ≤ L.n) := by
  constructor
  · by_contra! h; exact hz (by simp [cross, L.low a h.1, L.low b h.2])
  · by_contra! h; exact hz (by simp [cross, L.high a h.1, L.high b h.2])

end Link
/-- We test the more extreme slope against the one closer to zero. -/
def Ordered (r s : ℝ) :=
  (1 < r ∧ r < s) ∨ (0 < s ∧ s < r ∧ r < 1)

theorem oriented {r s : ℝ} (ho : Ordered r s) {a b c e : ℕ}
    (heq : r^a * s^b = r^c * s^e)
    (h : ∀ u v : ℝ, 1 < u → u < v → u^a * v^b = u^c * v^e → a = c ∧ b = e) :
    a = c ∧ b = e := by
  rcases ho with ⟨hr,hrs⟩ | ⟨hs,hsr,hr⟩
  · exact h r s hr hrs heq
  · apply h r⁻¹ s⁻¹ (one_lt_inv (hs.trans hsr) hr) (by simpa only [one_div] using one_div_lt_one_div_of_lt hs hsr)
    simp only [inv_pow, ← mul_inv, heq]

namespace Link
variable (L : Link d)

theorem min_unique {r s : ℝ} (ho : Ordered r s) {a b : ℕ}
    (hz : L.cross a b ≠ 0) (heq : r^a * s^b = r^L.m * s^0) :
    a = L.m ∧ b = 0 := by
  apply oriented ho heq
  intro u v hu huv h
  rw [pow_zero, mul_one] at h
  have u0 := zero_lt_one.trans hu
  rcases (L.shape hz).1 with ha | hb
  · by_cases hb0 : b = 0
    · rw [hb0, pow_zero, mul_one] at h
      exact ⟨(pow_right_strictMono hu).injective h, hb0⟩
    have h1 : 1 < v^b := one_lt_pow (hu.trans huv) hb0
    exact False.elim ((lt_of_le_of_lt (pow_le_pow_right hu.le ha)
      (lt_mul_of_one_lt_right (pow_pos u0 a) h1)).ne h.symm)
  · have h1 := pow_lt_pow_left huv u0.le L.hm.ne'
    have h2 := pow_le_pow_right (hu.trans huv).le hb
    have h3 := le_mul_of_one_le_left (pow_pos (u0.trans huv) b).le (one_le_pow_of_one_le hu.le a)
    exact False.elim ((h1.trans_le (h2.trans h3)).ne h.symm)

theorem max_unique {r s : ℝ} (ho : Ordered r s) {a b : ℕ} (ha : a ≤ d) (hb : b ≤ d)
    (hz : L.cross a b ≠ 0) (heq : r^a * s^b = r^L.n * s^d) :
    a = L.n ∧ b = d := by
  apply oriented ho heq
  intro u v hu huv h
  have hv := hu.trans huv
  have u0 := zero_lt_one.trans hu
  have v0 := zero_lt_one.trans hv
  rcases (L.shape hz).2 with hn | hn
  · have ea : a = L.n := by
      by_contra he
      exact (mul_lt_mul_of_pos_right (pow_lt_pow_right hu (lt_of_le_of_ne hn he))
        (pow_pos v0 b) |>.trans_le (mul_le_mul_of_nonneg_left
          (pow_le_pow_right hv.le hb) (pow_pos u0 _).le)).ne h
    rw [ea] at h
    exact ⟨ea, (pow_right_strictMono hv).injective (mul_left_cancel₀ (pow_pos u0 _).ne' h)⟩
  · have hl : u^d * v^L.n < u^L.n * v^d := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt L.nd
      have hd : ∀ l : ℕ, l = L.n + (k+1) → u^l * v^L.n < u^L.n * v^l := by
        intro l hl; rw [hl, pow_add, pow_add]
        have hh := pow_lt_pow_left huv u0.le (show k+1 ≠ 0 by omega)
        convert mul_lt_mul_of_pos_left hh (mul_pos (pow_pos u0 L.n) (pow_pos v0 L.n)) using 1 <;> ring
      exact hd d (by omega)
    exact False.elim ((lt_of_le_of_lt (mul_le_mul (pow_le_pow_right hu.le ha)
      (pow_le_pow_right hv.le hn) (pow_pos v0 _).le (pow_pos u0 _).le) hl).ne h)

def levels (d : ℕ) := (d+1)*(d+1)

def entry (s p : ℝ) (i b : ℕ) : ℝ :=
  (L.A b - p * (L.A b + L.B b)) * (s^b)^i

def row (s p : ℝ) (i k : ℕ) (v : ℕ → ℝ) :=
  ∑ b ∈ range (d+1), L.entry s p i b * v (k+b)

/-- At the trial multiplier, every shifted row annihilates the vector of powers. -/
theorem truth (s x : ℝ) (hs : 0 < s) (hx : 0 < x) (i k : ℕ) :
    L.row s (L.p (x*s^i)) i k (fun j => x^j) = 0 := by
  let z := x*s^i
  calc
    _ = x^k * (poly d L.A z - L.p z * L.total z) := by
      unfold row entry total poly
      rw [← sum_add_distrib, mul_sum (a := L.p z), ← sum_sub_distrib, mul_sum]
      apply sum_congr rfl
      intro b _
      dsimp [z]
      rw [pow_add, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm b i]
      ring
    _ = 0 := by
      rw [p, div_mul_cancel₀ _ (L.total_pos (mul_pos hx (pow_pos hs i))).ne', sub_self, mul_zero]

def pairs (d : ℕ) := range (d+1) ×ˢ range (d+1)
def base (r s : ℝ) (j : ℕ × ℕ) := r^j.1 * s^j.2
def weight (x : ℝ) (k : ℕ) (v : ℕ → ℝ) (j : ℕ × ℕ) :=
  L.cross j.1 j.2 * x^j.1 * v (k+j.2)

theorem expansion (r s x : ℝ) (hr : 0 < r) (hx : 0 < x) (i k : ℕ) (v : ℕ → ℝ) :
    (∑ j ∈ pairs d, L.weight x k v j * base r s j ^ i) =
    L.total (x*r^i) * L.row s (L.p (x*r^i)) i k v := by
  let z := x*r^i
  have hc (b : ℕ) : L.total z * (L.A b - L.p z * (L.A b + L.B b)) =
      poly d L.B z * L.A b - poly d L.A z * L.B b := by
    have he : L.total z * L.p z = poly d L.A z :=
      mul_div_cancel₀ _ (L.total_pos (mul_pos hx (pow_pos hr i))).ne'
    rw [mul_sub, ← mul_assoc, he, total]
    ring
  rw [pairs, sum_product, sum_comm, row, mul_sum]
  apply sum_congr rfl
  intro b _
  change _ = L.total z * (L.entry s (L.p z) i b * v (k+b))
  rw [entry, ← mul_assoc, ← mul_assoc, hc]
  simp only [poly, sum_mul, ← sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  simp only [weight, cross, base, z, mul_pow, ← pow_mul, Nat.mul_comm i a]
  ring

theorem endpoints {r s x : ℝ} (ho : Ordered r s) (hr : 0 < r) (hx : 0 < x)
    (k : ℕ) (v : ℕ → ℝ)
    (h : ∀ i, i < levels d → L.row s (L.p (x*r^i)) i k v = 0) :
    v k = 0 ∧ v (k+d) = 0 := by
  have hz (i) (hi : i < (pairs d).card) :
      ∑ j ∈ pairs d, L.weight x k v j * base r s j ^ i = 0 := by
    rw [L.expansion r s x hr hx, h i (by simpa [pairs, levels] using hi), mul_zero]
  have kill (a b : ℕ) (ha : a ≤ d) (hb : b ≤ d) (hc : L.cross a b ≠ 0)
      (hu : ∀ u w, u ≤ d → w ≤ d → L.cross u w ≠ 0 → r^u * s^w = r^a * s^b →
        u = a ∧ w = b) : v (k+b) = 0 := by
    have h0 : L.weight x k v (a,b) = 0 := by
      apply isolate (pairs d) (base r s) _ (a,b) (by simp [pairs]; omega) _ hz
      rintro ⟨u,w⟩ huw hf he
      simp only [pairs, mem_product, mem_range, Nat.lt_succ_iff] at huw
      have hc' : L.cross u w ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hf)
      exact Prod.ext (hu u w huw.1 huw.2 hc' he).1 (hu u w huw.1 huw.2 hc' he).2
    exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hc (pow_pos hx a).ne')
  constructor
  · exact kill L.m 0 L.md (Nat.zero_le _) L.lower (fun _ _ _ _ => L.min_unique ho)
  · exact kill L.n d L.nd.le le_rfl L.upper (fun _ _ => L.max_unique ho)

end Link
end RationalPanel
