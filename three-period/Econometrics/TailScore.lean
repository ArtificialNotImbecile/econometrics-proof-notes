import Econometrics.Chords
import Econometrics.DuoSharp

noncomputable section
open Real Set MeasureTheory
namespace Identification.Tail
open Link Duo Quad
variable {L : Link} {p q : ℝ}
structure Shape (L : Link) (p q : ℝ) where
  C : ℝ
  t : ℝ
  hp : 0 < p
  hq : 0 < q
  hc : 0 < C
  eqn : ∀ z, L.odds z = C * ratio p q (z-t)

def score (C r s t u v w : ℝ) : Fin 6 → ℝ :=
  ![C*r*(v-w),C*s*(w-u),C*t*(u-v),s*w-t*v,t*u-r*w,r*v-s*u]

theorem score_eq (C r s t u v w a b c : ℝ) :
    pairing (score C r s t u v w) (mix6 (C*a) (C*b) (C*c)) =
    -(C^2 * area (r*a) (s*b) (t*c) (u*(1+a)) (v*(1+b)) (w*(1+c))) := by
  simp [pairing_six,score,mix6,area]
  ring

namespace Shape
variable (S : Shape L p q)
def first (_S : Shape L p q) (b z : ℝ) := exp ((p+q)*b*z)
def second (_S : Shape L p q) (b z : ℝ) := exp (q*b*z)
def w (Z : Fin 3 → ℝ) (b : ℝ) :=
  score S.C (S.first b (Z 0)) (S.first b (Z 1)) (S.first b (Z 2))
    (S.second b (Z 0)) (S.second b (Z 1)) (S.second b (Z 2))
def AA (a b c z : ℝ) := exp (p*(b-c)*z)*exp (q*(b-c)*z)*ratio p q (S.t-a+c*z)
def BB (a b c z : ℝ) := exp (q*(b-c)*z)*(1+ratio p q (S.t-a+c*z))

theorem scaled (a b c z : ℝ) :
    S.first b z * ratio p q (a + (-z)*c-S.t) = exp ((p+q)*(a-S.t))*S.AA a b c z ∧
    S.second b z * (1+ratio p q (a + (-z)*c-S.t)) = exp (q*(a-S.t))*S.BB a b c z := by
  obtain ⟨h,k⟩ := flip S.hp S.hq (a + (-z)*c-S.t)
  rw [show -(a + -z*c-S.t)=S.t-a+c*z by ring] at h k
  constructor
  · rw [h,first,AA,← mul_assoc,← exp_add,← exp_add,← mul_assoc,← exp_add]
    congr 2
    ring
  · rw [k,second,BB,← mul_assoc,← exp_add,← mul_assoc,← exp_add]
    congr 2
    ring

def D (Z : Fin 3 → ℝ) (a b c : ℝ) :=
  area (S.AA a b c (Z 0)) (S.AA a b c (Z 1)) (S.AA a b c (Z 2))
       (S.BB a b c (Z 0)) (S.BB a b c (Z 1)) (S.BB a b c (Z 2))

theorem conditional (Z : Fin 3 → ℝ) (a b c : ℝ) :
    pairing (S.w Z b) (L.cell (-Z) c a ∘ six) =
    L.cell (-Z) c a (emptyPath 3) * (-(S.C^2 *
      (exp ((p+q)*(a-S.t))*exp (q*(a-S.t)) * S.D Z a b c))) := by
  rw [mixed_score]
  simp only [w,Pi.neg_apply,S.eqn,score_eq,(S.scaled a b c _).1,(S.scaled a b c _).2]
  unfold D area
  ring

theorem truth (Z : Fin 3 → ℝ) (a b : ℝ) : S.D Z a b b = 0 := by
  simp only [D,area,AA,BB,sub_self,mul_zero,zero_mul,exp_zero,one_mul]
  ring

theorem alternative (Z : Fin 3 → ℝ) (h : Z 0 < Z 1) (k : Z 1 < Z 2)
    (a b c : ℝ) (hb : c < b) (hc : 0 ≤ c) : 0 < S.D Z a b c := by
  let f := fun z => ratio p q (S.t-a+c*z)
  have hm : Monotone f := (ratio_convex S.hp S.hq).1.comp
    (show Monotone (fun z => S.t-a+c*z) from fun _ _ e =>
      add_le_add_left (mul_le_mul_of_nonneg_left e hc) _)
  have hi : ConvexOn ℝ univ (fun z => (f z)⁻¹) := by
    have e (z) : (f z)⁻¹ = ratio q p (a-S.t+(-c)*z) := by
      dsimp only [f]
      rw [reciprocal p q]
      congr 1
      ring
    simp_rw [e]
    exact affine_convex (ratio_convex S.hq S.hp).2 _ _
  exact split_sign (mul_pos S.hp (sub_pos.mpr hb)) (mul_pos S.hq (sub_pos.mpr hb))
    h k (fun _ => ratio_pos S.hp S.hq _) hm (affine_convex (ratio_convex S.hp S.hq).2 _ _) hi

theorem separate (S : Shape L p q) (Z : Fin 3 → ℝ) (h : Z 0 < Z 1) (k : Z 1 < Z 2)
    {b c : ℝ} (hb : c < b) (hc : 0 ≤ c)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (∀ y, L.law (-Z) b μ y = L.law (-Z) c ν y) → False := by
  apply no_equal_laws (S.w Z b)
  · intro a; rw [S.conditional,S.truth]; ring
  · intro a
    rw [S.conditional]
    exact mul_neg_of_pos_of_neg (L.empty_pos _ _ _) (neg_neg_of_pos
      (mul_pos (sq_pos_of_pos S.hc) (mul_pos (mul_pos (exp_pos _) (exp_pos _))
       (S.alternative Z h k a b c hb hc))))
end Shape
end Identification.Tail
