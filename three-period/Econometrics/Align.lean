import Econometrics.TailMain

noncomputable section
open Real Set Topology Filter
namespace Identification.Tail
open Link Quad Duo
variable {L : Link} {X : Fin 3 → ℝ} {p q A H x y s : ℝ} {w : Fin 6 → ℝ}

def R (L : Link) (p t : ℝ) := L.odds t / exp (p*t)

theorem R_pos (L : Link) (p t : ℝ) : 0 < R L p t := div_pos (L.odds_pos t) (exp_pos _)

theorem constant_R {a b : ℝ} (hp : 0 < p) (hl : ¬L.Logistic)
    (he : ∀ t, a+b*R L p t = 0) : a=0 ∧ b=0 := by
  by_cases h : b = 0
  · exact ⟨by simpa [h] using he 0,h⟩
  exfalso
  apply hl
  refine ⟨p,log (R L p 0),hp,?_⟩
  intro z
  have ef : R L p z = R L p 0 := by
    apply mul_left_cancel₀ h
    linarith only [he z,he 0]
  rw [exp_add,exp_log (R_pos _ _ _),← ef,R,div_mul_cancel₀ _ (exp_pos _).ne']

def aligned (v : Fin 6 → ℝ) (a b c u r : ℝ) :=
  u*(v 0*a+v 1*b+v 2*c) + r*(v 3*(b*c)+v 4*(a*c)+v 5*(a*b))

theorem align {z d e : ℝ}
    (h : test w (L.odds (z+d)/exp (p*d)) (L.odds z) (L.odds (z+e)/exp (p*e))=0) :
    aligned w (R L p (z+d)) (R L p z) (R L p (z+e)) 1 (exp (p*z)) = 0 ∧
    aligned w (R L p (z+d)) (R L p z) (R L p (z+e)) (exp (p*z))⁻¹ 1 = 0 := by
  have k (r : ℝ) : L.odds (z+r)/exp (p*r) = R L p (z+r)*exp (p*z) := by
    rw [R,mul_add,exp_add]; field_simp; ring
  have l : L.odds z = R L p z*exp (p*z) := (div_mul_cancel₀ _ (exp_pos _).ne').symm
  rw [k d,k e,l,test_eq] at h
  constructor
  · apply mul_left_cancel₀ (exp_pos (p*z)).ne'
    unfold aligned
    linear_combination h
  · apply mul_left_cancel₀ (sq_pos_of_pos (exp_pos (p*z))).ne'
    unfold aligned
    field_simp
    linear_combination exp (p*z)*h

theorem aligned_limit {v : ℕ → Fin 6 → ℝ} {f g h u r : ℕ → ℝ} {a b c i j : ℝ}
    (hv : ∀ k, Tendsto (fun n => v n k) atTop (𝓝 (w k)))
    (hf : Tendsto f atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 b))
    (hh : Tendsto h atTop (𝓝 c)) (hu : Tendsto u atTop (𝓝 i))
    (hr : Tendsto r atTop (𝓝 j)) (he : ∀ n, aligned (v n) (f n) (g n) (h n) (u n) (r n) = 0) :
    aligned w a b c i j = 0 := by
  exact lim_zero ((hu.mul ((((hv 0).mul hf).add ((hv 1).mul hg)).add ((hv 2).mul hh))).add
    (hr.mul ((((hv 3).mul (hg.mul hh)).add ((hv 4).mul (hf.mul hh))).add
      ((hv 5).mul (hf.mul hg))))) he

theorem down {r : ℕ → ℝ} (h : Tendsto r atTop atTop) (hx : x < 0) (t : ℝ) :
    Tendsto (fun n => t+x*r n) atTop atBot :=
  tendsto_atBot_add_const_left _ t (h.const_mul_atTop_of_neg hx)

theorem up {r : ℕ → ℝ} (h : Tendsto r atTop atTop) (hx : 0 < x) (t : ℝ) :
    Tendsto (fun n => t+x*r n) atTop atTop :=
  tendsto_atTop_add_const_left _ t (h.const_mul_atTop hx)

variable {v : ℕ → Fin 6 → ℝ} {r : ℕ → ℝ}

def system (L : Link) (p x y : ℝ) (v : ℕ → Fin 6 → ℝ) (r : ℕ → ℝ) :=
  ∀ n t, test (v n) (L.odds (t+x*r n)/exp (p*(x*r n))) (L.odds t)
    (L.odds (t+y*r n)/exp (p*(y*r n))) = 0

theorem move_down (T : Ends L p p A H) (hl : ¬ L.Logistic) (hx : x ≤ 0) (hy : 0 < y)
    (hr : Tendsto r atTop atTop) (hv : ∀ i, Tendsto (fun n => v n i) atTop (𝓝 (w i)))
    (he : system L p x y v r) : (w 0+w 1)*A = 0 ∧ w 2=0 := by
  apply constant_R T.hp hl
  intro t
  have h := down hr (neg_lt_zero.mpr hy) t
  have h' := down hr (sub_neg.mpr (hx.trans_lt hy)) t
  have e : aligned w A A (R L p t) 1 0 = 0 := by
    apply aligned_limit hv ((show Tendsto (R L p) atBot (𝓝 A) from T.lo).comp h')
      ((show Tendsto (R L p) atBot (𝓝 A) from T.lo).comp h) tendsto_const_nhds
      tendsto_const_nhds ((left_small T.hp).comp h)
    intro n
    have k := (align (he n (t+ -y*r n))).1
    rw [show t+ -y*r n+x*r n=t+(x-y)*r n by ring,show t+ -y*r n+y*r n=t by ring] at k
    exact k
  unfold aligned at e
  linear_combination e

theorem move_up (T : Ends L p p A H) (hl : ¬ L.Logistic) (hx : x < 0) (hy : 0 < y)
    (hr : Tendsto r atTop atTop) (hv : ∀ i, Tendsto (fun n => v n i) atTop (𝓝 (w i)))
    (he : system L p x y v r) : w 3 = 0 ∧ w 4+w 5=0 := by
  suffices w 3*(H*H) = 0 ∧ (w 4+w 5)*H=0 by simpa [T.hh.ne'] using this
  apply constant_R T.hp hl
  intro t
  have h := up hr (neg_pos.mpr hx) t
  have h' := up hr (sub_pos.mpr (hx.trans hy)) t
  have hh : Tendsto (fun u => (exp (p*u))⁻¹) atTop (𝓝 0) := by
    simpa only [neg_mul,exp_neg] using small_exp (neg_lt_zero.mpr T.hp)
  have e : aligned w (R L p t) H H 0 1 = 0 := by
    apply aligned_limit hv tendsto_const_nhds
      ((show Tendsto (R L p) atTop (𝓝 H) from T.hi).comp h)
      ((show Tendsto (R L p) atTop (𝓝 H) from T.hi).comp h') (hh.comp h) tendsto_const_nhds
    intro n
    have k := (align (he n (t+ -x*r n))).2
    rw [show t+ -x*r n+x*r n=t by ring,show t+ -x*r n+y*r n=t+(y-x)*r n by ring] at k
    exact k
  unfold aligned at e
  linear_combination e

end Identification.Tail
