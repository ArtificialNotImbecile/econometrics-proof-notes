import Econometrics.Scale

noncomputable section
open Real Set Topology Filter
namespace Identification.Tail
open Link Quad Duo
variable {L : Link} {X : Fin 3 → ℝ} {p q A H x y s : ℝ} {w : Fin 6 → ℝ}

theorem subseq (w : ℕ → Fin 6 → ℝ) (hw : ∀ n, ‖w n‖ = 1) :
    ∃ v : Fin 6 → ℝ, ‖v‖ = 1 ∧ ∃ φ : ℕ → ℕ, Tendsto (fun n => (φ n : ℝ)) atTop atTop ∧
      ∀ i, Tendsto (fun n => w (φ n) i) atTop (𝓝 (v i)) := by
  have hs (n) : w n ∈ Metric.sphere 0 1 := by rw [Metric.mem_sphere,dist_zero_right,hw]
  obtain ⟨v,hv,φ,hφ,h⟩ := (isCompact_sphere (0 : Fin 6 → ℝ) 1).tendsto_subseq hs
  rw [Metric.mem_sphere,dist_zero_right] at hv
  exact ⟨v,hv,φ,tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop,tendsto_pi_nhds.mp h⟩

theorem lim_zero {α : Type*} {l : Filter α} [l.NeBot] {f : α → ℝ} {a : ℝ}
    (h : Tendsto f l (𝓝 a)) (e : ∀ i, f i = 0) : a = 0 :=
  tendsto_nhds_unique (h.congr' (eventually_of_forall e)) tendsto_const_nhds

theorem test_limit {v : ℕ → Fin 6 → ℝ} {f g h : ℕ → ℝ} {a b c : ℝ}
    (hv : ∀ i, Tendsto (fun n => v n i) atTop (𝓝 (w i)))
    (hf : Tendsto f atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 b))
    (hh : Tendsto h atTop (𝓝 c)) (he : ∀ n, test (v n) (f n) (g n) (h n) = 0) :
    test w a b c = 0 := by
  simp only [test_eq] at he ⊢
  exact lim_zero ((((((hv 0).mul hf).add ((hv 1).mul hg)).add ((hv 2).mul hh)).add
    ((hv 3).mul (hg.mul hh))).add ((hv 4).mul (hf.mul hh)) |>.add ((hv 5).mul (hf.mul hg))) he

theorem small_exp {r : ℝ} (h : r < 0) :
    Tendsto (fun t : ℝ => exp (r*t)) atTop (𝓝 0) :=
  tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg h)

theorem small_inv {r K : ℝ} (hr : 0 < r) (_hk : 0 < K) :
    Tendsto (fun t : ℝ => (K*exp (r*t))⁻¹) atTop (𝓝 0) := by
  simpa only [neg_mul,exp_neg,mul_inv,mul_zero] using
    (small_exp (neg_lt_zero.mpr hr)).const_mul K⁻¹

theorem last_pair (T : Ends L p q A H) (h3 : w 3 = 0)
    (h : ∀ t, test w (A*exp (p*t)) (L.odds t) (H*exp (q*t)) = 0) :
    w 4+w 5 = 0 := by
  have hx := small_inv T.hp T.ha
  have hy := small_inv T.hq T.hh
  have ht : Tendsto (fun t => L.odds t/(H*exp (q*t))) atTop (𝓝 1) := by
    simpa only [div_div_eq_mul_div,div_div, mul_comm _ H,div_self T.hh.ne'] using
      T.hi.div_const H
  have k := ((hy.const_mul (w 0)).add ((ht.mul hx).const_mul (w 1))).add
    (hx.const_mul (w 2)) |>.add_const (w 4) |>.add (ht.const_mul (w 5))
  suffices w 0*0+w 1*(1*0)+w 2*0+w 4+w 5*1 = 0 by simpa using this
  apply lim_zero k
  intro t
  have e := h t
  rw [test_eq,h3,zero_mul] at e
  have ha := T.ha
  have hh := T.hh
  apply Eq.trans _ (div_eq_zero_iff.mpr (Or.inl e : _ ∨ A*exp (p*t)*(H*exp (q*t)) = 0))
  field_simp
  ring

structure Bridge (L : Link) (p q A H : ℝ) where
  u : ℝ
  v : ℝ
  d : ℝ
  hu : 0 ≤ u
  hd : 0 ≤ d
  nz : ¬ (u=0 ∧ v=0 ∧ d=0)
  extra : Extra L q → u+v=0
  eqn : ∀ t, (u-d*(A*exp (p*t)))*(L.odds t-H*exp (q*t)) =
    u*(A*exp (p*t))-(u+v)*(H*exp (q*t))

theorem bridge (T : Ends L p q A H) (hpq : p < q)
    (h : L.Identifies X) (hl : X 0 < X 1) (hr : X 1 < X 2) :
    Nonempty (Bridge L p q A H) := by
  let x := X 0-X 1
  let y := X 2-X 1
  have hx : x < 0 := sub_neg.mpr hl
  have hy : 0 < y := sub_pos.mpr hr
  choose w hw using fun n : ℕ => frame T (show x = _ from rfl) (show y = _ from rfl) h (n:ℝ)
  obtain ⟨v,hu,φ,hφ,hv⟩ := subseq w (fun n => (hw n).unit)
  have hj := (J_limit (mul_neg_of_neg_of_pos (sub_neg.mpr hpq) hy)).comp hφ
  have hk := (J_limit (mul_neg_of_pos_of_neg (sub_pos.mpr hpq) hx)).comp hφ
  have l := lim_zero (((hv 0).add (hv 1)).add ((hv 2).mul hj)) (fun n => (hw (φ n)).low)
  have r := lim_zero ((hv 3).add (hk.mul ((hv 4).add (hv 5)))) (fun n => (hw (φ n)).high)
  have hl' := ge_of_tendsto (((hv 0).const_mul x).add (((hv 2).const_mul y).mul hj))
    (eventually_of_forall fun n => (hw (φ n)).left)
  have hr' := ge_of_tendsto ((((hv 4).add (hv 5)).const_mul x).sub ((hv 5).const_mul y))
    (eventually_of_forall fun n => (hw (φ n)).right)
  simp only [mul_zero,zero_mul,add_zero] at l r hl'
  have he (t) : test v (A*exp (p*t)) (L.odds t) (H*exp (q*t)) = 0 :=
    test_limit (v := fun n => w (φ n)) hv ((T.left_at hx t).comp hφ) tendsto_const_nhds
      ((T.right_at hy t).comp hφ) (fun n => (hw (φ n)).eqn t)
  have h45 := last_pair T r he
  refine ⟨⟨v 1,v 2,v 4,?_,?_,?_,?_,?_⟩⟩
  · by_contra! hh
    exact (mul_neg_of_neg_of_pos hx (show 0 < v 0 by linarith)).not_le hl'
  · rw [h45,mul_zero] at hr'
    by_contra! hh
    have := mul_pos hy (show 0 < v 5 by linarith)
    linarith
  · rintro ⟨a,b,c⟩
    have ev : v = 0 := by
      ext i
      fin_cases i <;> simp <;> linarith
    simp [ev] at hu
  · intro e
    simpa using lim_zero ((((hv 0).mul hk).add (hv 1)).add (hv 2))
      (fun n => (hw (φ n)).extra e)
  · intro t
    have ee := he t
    rw [test_eq,r,show v 0 = -v 1 by linarith,show v 5 = -v 4 by linarith] at ee
    linear_combination ee

end Identification.Tail
