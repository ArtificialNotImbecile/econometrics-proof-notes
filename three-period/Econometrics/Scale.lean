import Econometrics.EdgeTests

noncomputable section
open Real Set Topology Filter
namespace Identification.Tail
open Link Quad Duo
variable {L : Link} {X : Fin 3 → ℝ} {p q A H x y s : ℝ} {w : Fin 6 → ℝ}

def Extra (L : Link) (q : ℝ) := ∀ x y s w, van L x y s w → pairing w (edge x y q s) = 0

def rescale (u v : ℝ) (w : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![w 0*u,w 1,w 2*v,w 3*v,w 4*u*v,w 5*u]

theorem rescaled_test (w : Fin 6 → ℝ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (a b c : ℝ) : test (rescale u v w) (a/u) b (c/v) = test w a b c := by
  simp [test_eq,rescale]
  field_simp
  ring

theorem test_smul (w : Fin 6 → ℝ) (r a b c : ℝ) :
    test (r • w) a b c = r * test w a b c := by
  simp [test_eq]
  ring

theorem rescale_ne {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : w ≠ 0) :
    rescale u v w ≠ 0 := by
  intro h
  apply hw
  ext i
  have k := congrFun h i
  fin_cases i <;> simpa [rescale,hu.ne',hv.ne'] using k

def U (p x s : ℝ) := exp (p*(x*s))
def J (p q y s : ℝ) := U p y s / U q y s

theorem J_limit (h : (p-q)*y < 0) : Tendsto (J p q y) atTop (𝓝 0) := by
  have ht := tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg h)
  simpa only [Function.comp_def,id_eq,mul_assoc,sub_mul,exp_sub,J,U] using ht

structure Frame (L : Link) (p q x y s : ℝ) (w : Fin 6 → ℝ) : Prop where
  unit : ‖w‖ = 1
  low : w 0 + w 1 + w 2 * J p q y s = 0
  high : w 3 + J q p x s * (w 4+w 5) = 0
  left : 0 ≤ x*w 0 + y*w 2 * J p q y s
  right : 0 ≤ x*(w 4+w 5)-y*w 5
  extra : Extra L q → w 0 * J q p x s + w 1 + w 2 = 0
  eqn : ∀ t, test w (L.odds (t+x*s)/U p x s) (L.odds t) (L.odds (t+y*s)/U q y s) = 0

theorem unit_scale (w : Fin 6 → ℝ) (hw : w ≠ 0) : ‖‖w‖⁻¹ • w‖ = 1 := by
  rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel (norm_ne_zero_iff.mpr hw)]

set_option maxHeartbeats 750000 in
theorem frame (T : Ends L p q A H) (hx : x=X 0-X 1) (hy : y=X 2-X 1)
    (h : L.Identifies X) (s : ℝ) : ∃ w, Frame L p q x y s w := by
  obtain ⟨w,hw⟩ := tangent (six_mixed _ X) h s
  have hv : van L x y s w := by rw [hx,hy]; exact recenter hw.vanish
  obtain ⟨lo,hi⟩ := edge_zero T hv
  obtain ⟨sl,sr⟩ := edge_sign T hw hx hy
  simp [pairing_six,edge,swap,speed,neg_mul,exp_neg] at lo hi sl sr
  let W := rescale (U p x s) (U q y s) w
  have hw' : w ≠ 0 := fun e => by have := hw.unit; simp [e] at this
  have hn : W ≠ 0 := rescale_ne (exp_pos _) (exp_pos _) hw'
  let r := ‖W‖⁻¹
  have hr : 0 < r := inv_pos.mpr (norm_pos_iff.mpr hn)
  refine ⟨r • W,unit_scale W hn,?_,?_,?_,?_,?_,?_⟩
  · simp [J,W,U,rescale]
    field_simp
    linear_combination r * exp (q*(y*s)) * lo
  · simp [J,W,U,rescale]
    field_simp
    field_simp at hi
    linear_combination r * exp (p*(x*s)) * hi
  · have h₁ : 0 ≤ x*(w 0*exp (p*(x*s))) + y*w 2*exp (p*(y*s)) := by
      apply nonneg_of_mul_nonneg_right _ T.hp
      linarith only [sl]
    simp [J,W,U,rescale]
    field_simp
    apply div_nonneg _ (exp_pos _).le
    linarith only [mul_nonneg (mul_pos hr (exp_pos (q*(y*s)))).le h₁]
  · have h₁ : 0 ≤ x*(w 4 + w 5*(exp (q*(y*s)))⁻¹)-y*(w 5*(exp (q*(y*s)))⁻¹) := by
      apply nonneg_of_mul_nonneg_right _ T.hq
      linarith only [sr,congrArg (fun z => q*x*z) hi]
    have h₂ := mul_nonneg (exp_pos (q*(y*s))).le h₁
    field_simp at h₂
    simp [W,U,rescale]
    linarith only [mul_nonneg (mul_pos hr (exp_pos (p*(x*s)))).le (sub_nonneg.mpr h₂)]
  · intro he
    have hh := he _ _ _ _ hv
    simp [pairing_six,edge] at hh
    simp [J,W,U,rescale]
    field_simp
    linear_combination r * exp (p*(x*s)) * hh
  · intro t
    dsimp only [W,U]
    rw [test_smul,rescaled_test w (exp_pos _) (exp_pos _),hv,mul_zero]

end Identification.Tail
