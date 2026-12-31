import Econometrics.TailData

noncomputable section
open Real Filter Topology Set
namespace Identification.Tail
open Link Duo Quad
variable {L : Link} {X : Fin 3 → ℝ} {p q A H x y s : ℝ} {w : Fin 6 → ℝ}

def swap (w : Fin 6 → ℝ) : Fin 6 → ℝ := ![w 3,w 4,w 5,w 0,w 1,w 2]
def edge (x y p s : ℝ) : Fin 6 → ℝ := ![exp (p*(x*s)),1,exp (p*(y*s)),0,0,0]
def speed (x y p s : ℝ) : Fin 6 → ℝ :=
  ![exp (p*(x*s))*(p*x),0,exp (p*(y*s))*(p*y),0,0,0]

theorem edge_deriv (x y p s : ℝ) (i : Fin 6) :
    HasDerivAt (fun t => edge x y p t i) (speed x y p s i) s := by
  have d (j : ℝ) : HasDerivAt (fun t => exp (p*(j*t))) (exp (p*(j*s))*(p*j)) s := by
    simpa using (((hasDerivAt_id' s).const_mul j).const_mul p).exp
  fin_cases i
  · exact d x
  · exact hasDerivAt_const s 1
  · exact d y
  all_goals exact hasDerivAt_const s 0

theorem swap_at (w v : Fin 6 → ℝ) : pairing w (swap v) = pairing (swap w) v := by
  simp [pairing_six,swap]
  ring

theorem swap_test (w : Fin 6 → ℝ) {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    test (swap w) a⁻¹ b⁻¹ c⁻¹ = test w a b c / (a*b*c) := by
  simp [test_eq,swap]
  field_simp
  ring

theorem limit_edge {l : Filter ℝ} {g : ℝ → ℝ}
    (h : ∀ z, Tendsto (fun t => g (t+z) / exp (p*t)) l (𝓝 (A * exp (p*z))))
    (hz : ∀ z, Tendsto (fun t => g (t+z)) l (𝓝 0)) (x y s : ℝ) (w : Fin 6 → ℝ) :
    Tendsto (fun t => test w (g (t+x*s)) (g t) (g (t+y*s)) / exp (p*t)) l
      (𝓝 (A * pairing w (edge x y p s))) := by
  have a := h (x*s)
  have b := h 0
  simp only [add_zero,mul_zero,exp_zero,mul_one] at b
  have c := h (y*s)
  have hl := (((((a.const_mul (w 0)).add (b.const_mul (w 1))).add
    (c.const_mul (w 2))).add ((b.mul (hz (y*s))).const_mul (w 3))).add
    ((a.mul (hz (y*s))).const_mul (w 4))).add ((b.mul (hz (x*s))).const_mul (w 5))
  have he : A*pairing w (edge x y p s) =
      w 0*(A*exp (p*(x*s))) + w 1*A + w 2*(A*exp (p*(y*s))) := by
    simp [pairing_six,edge]; ring
  simp only [mul_zero,add_zero] at hl
  rw [he]
  apply hl.congr'
  apply eventually_of_forall
  intro t
  simp only [test_eq]
  ring

theorem left_test (T : Ends L p q A H)
    (h : ∀ t, 0 ≤ test w (L.odds (t+x*s)) (L.odds t) (L.odds (t+y*s))) :
    0 ≤ pairing w (edge x y p s) :=
  nonneg_of_mul_nonneg_right (ge_of_tendsto (limit_edge (at_neg T.lo) T.low_zero x y s w)
    (eventually_of_forall fun t => div_nonneg (h t) (exp_pos _).le)) T.ha

theorem right_test (T : Ends L p q A H)
    (h : ∀ t, 0 ≤ test w (L.odds (t+x*s)) (L.odds t) (L.odds (t+y*s))) :
    0 ≤ pairing (swap w) (edge x y (-q) s) := by
  apply nonneg_of_mul_nonneg_right _ (inv_pos.mpr T.hh)
  apply ge_of_tendsto (limit_edge (at_pos T.inv) T.high_zero x y s (swap w))
  apply eventually_of_forall
  intro t
  rw [swap_test _ (L.odds_pos _) (L.odds_pos _) (L.odds_pos _)]
  exact div_nonneg (div_nonneg (h _) (mul_pos (mul_pos (L.odds_pos _) (L.odds_pos _))
    (L.odds_pos _)).le) (exp_pos _).le

theorem edge_zero (T : Ends L p q A H) (h : van L x y s w) :
    pairing w (edge x y p s) = 0 ∧ pairing (swap w) (edge x y (-q) s) = 0 := by
  have hn : van L x y s (-w) := by
    intro t
    have e := h t
    simp only [test,pairing,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib] at e ⊢
    rw [e,neg_zero]
  have h₁ := left_test T (w := -w) (x := x) (y := y) (s := s) (fun t => (hn t).ge)
  have h₂ := right_test T (w := -w) (x := x) (y := y) (s := s) (fun t => (hn t).ge)
  have he : swap (-w) = -swap w := by ext i; fin_cases i <;> rfl
  rw [he] at h₂
  simp only [pairing,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib,neg_nonneg] at h₁ h₂
  exact ⟨le_antisymm h₁ (left_test T (fun t => (h t).ge)),
    le_antisymm h₂ (right_test T (fun t => (h t).ge))⟩

theorem from_cell
    (h : ∀ t, 0 ≤ pairing w (L.cell X s t ∘ six)) (t : ℝ) :
    0 ≤ test w (L.odds (t+(X 0-X 1)*s)) (L.odds t) (L.odds (t+(X 2-X 1)*s)) := by
  have k := h (t-X 1*s)
  rw [center] at k
  exact nonneg_of_mul_nonneg_right k (L.empty_pos _ _ _)

theorem edge_sign (T : Ends L p q A H) (h : L.Tangent X six s w)
    (hx : x=X 0-X 1) (hy : y=X 2-X 1) :
    0 ≤ pairing w (speed x y p s) ∧ 0 ≤ pairing (swap w) (speed x y (-q) s) := by
  subst x; subst y
  constructor
  · exact h.sign (edge _ _ p) _ (edge_deriv _ _ p _) (fun _ _ hu => left_test T (from_cell hu))
  · rw [← swap_at]
    apply h.sign (fun t => swap (edge (X 0-X 1) (X 2-X 1) (-q) t))
    · intro i
      fin_cases i
      · exact edge_deriv (X 0-X 1) (X 2-X 1) (-q) s 3
      · exact edge_deriv (X 0-X 1) (X 2-X 1) (-q) s 4
      · exact edge_deriv (X 0-X 1) (X 2-X 1) (-q) s 5
      · exact edge_deriv (X 0-X 1) (X 2-X 1) (-q) s 0
      · exact edge_deriv (X 0-X 1) (X 2-X 1) (-q) s 1
      · exact edge_deriv (X 0-X 1) (X 2-X 1) (-q) s 2
    · intro t u hu
      rw [swap_at]
      exact right_test T (from_cell hu)

end Identification.Tail
