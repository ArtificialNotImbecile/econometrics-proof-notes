import Econometrics.Bridge

noncomputable section
open Real Set Topology Filter
namespace Identification.Tail
open Link Quad Duo
variable {L : Link} {X : Fin 3 → ℝ} {p q A H x y s : ℝ} {w : Fin 6 → ℝ}

theorem duplicate_frame (_T : Ends L p q A H) (he : X 0 = X 1) (hi : L.Identifies X)
    (n : ℝ) : ∃ v : Fin 6 → ℝ, ‖v‖ = 1 ∧ v 1 = 0 ∧ v 4 = 0 ∧
      ∀ t, test v (L.odds t) (L.odds t) (L.odds (t+(-1)*n)/exp (p*((-1)*n))) = 0 := by
  by_cases hc : X 2 = X 0
  · exact (L.constant_fails X (X 0) (by intro i; fin_cases i <;> simp [he,hc]) hi).elim
  let r := -1*n/(X 2-X 1)
  have hr : (X 2-X 1)*r = -1*n :=
    mul_div_cancel₀ _ (sub_ne_zero.mpr (he ▸ hc : X 2 ≠ X 1))
  obtain ⟨w,hw⟩ := tangent (four_mixed _ he) hi r
  let v : Fin 6 → ℝ := ![w 0,0,w 1,w 2,0,w 3]
  have hn : v ≠ 0 := by
    intro e
    have hw0 : w = 0 := by
      ext i
      fin_cases i
      · exact congrFun e 0
      · exact congrFun e 2
      · exact congrFun e 3
      · exact congrFun e 5
    have := hw.unit
    simp [hw0] at this
  have hz : van L (X 0-X 1) (X 2-X 1) r v := by
    apply recenter
    intro a
    convert hw.vanish a using 1
    rw [pairing_six]
    have h4 (z : Fin 4 → ℝ) : pairing w z =
        w 0*z 0+(w 1*z 1+(w 2*z 2+w 3*z 3)) := by
      simp only [pairing,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
      rfl
    rw [h4]
    change w 0*_ + (0*_ + (w 1*_ + (w 2*_ + (0*_ + w 3*_)))) = _
    simp only [zero_mul,zero_add]; rfl
  let V := rescale 1 (exp (p*((-1)*n))) v
  have hv : V ≠ 0 := rescale_ne one_pos (exp_pos _) hn
  refine ⟨_,unit_scale _ hv,by simp [V,rescale,v],by simp [V,rescale,v],?_⟩
  intro t
  have k := rescaled_test v one_pos (exp_pos (p*((-1)*n))) (L.odds t) (L.odds t)
    (L.odds (t+(-1)*n))
  rw [div_one] at k
  have e := hz t
  rw [hr,he,sub_self,zero_mul,add_zero] at e
  rw [test_smul,k,e,mul_zero]


theorem repeat_fails (T : Ends L p q A H) (hpq : p < q) (he : X 0 = X 1)
    (hi : L.Identifies X) : False := by
  choose w hw using fun n : ℕ => duplicate_frame T he hi (n:ℝ)
  obtain ⟨v,hu,φ,hφ,hv⟩ := subseq w (fun n => (hw n).1)
  have h1 := lim_zero (hv 1) (fun n => (hw (φ n)).2.1)
  have h4 := lim_zero (hv 4) (fun n => (hw (φ n)).2.2.1)
  have e (t) : v 0*L.odds t + v 2*(A*exp (p*t)) +
      v 3*(L.odds t*(A*exp (p*t))) + v 5*(L.odds t*L.odds t) = 0 := by
    have k := test_limit (v := fun n => w (φ n)) hv (tendsto_const_nhds (x := L.odds t))
      (tendsto_const_nhds (x := L.odds t)) ((T.left_at neg_one_lt_zero t).comp hφ)
      (fun n => (hw (φ n)).2.2.2 t)
    simpa [test_eq,h1,h4] using k
  have hg : Tendsto (fun t => (L.odds t)⁻¹) atTop (𝓝 0) := by simpa using T.high_zero 0
  have hx := small_inv T.hp T.ha
  have hj : Tendsto (fun t => A*exp (p*t)/L.odds t) atTop (𝓝 0) := by
    have hh := ((small_exp (sub_neg.mpr hpq)).const_mul A).div T.hi T.hh.ne'
    simp only [mul_zero,zero_div] at hh
    apply hh.congr'
    refine eventually_of_forall fun t => ?_
    simp only [Pi.div_apply,sub_mul,exp_sub]
    have := L.odds_pos t
    field_simp
  have ha := T.ha
  have h5 : v 5 = 0 := by
    have k := ((hg.const_mul (v 0)).add ((hj.mul hg).const_mul (v 2))).add
      (hj.const_mul (v 3)) |>.add_const (v 5)
    suffices v 0*0+v 2*(0*0)+v 3*0+v 5 = 0 by simpa using this
    apply lim_zero k
    intro t
    have g := L.odds_pos t
    apply Eq.trans _ (div_eq_zero_iff.mpr (Or.inl (e t) : _ ∨ (L.odds t)^2=0))
    field_simp
    ring
  have h3 : v 3 = 0 := by
    have k := ((hx.const_mul (v 0)).add (hg.const_mul (v 2))).add_const (v 3)
    suffices v 0*0+v 2*0+v 3 = 0 by simpa using this
    apply lim_zero k
    intro t
    have g := L.odds_pos t
    have ee := e t
    rw [h5,zero_mul,add_zero] at ee
    apply Eq.trans _ (div_eq_zero_iff.mpr (Or.inl ee : _ ∨ (A*exp (p*t))*L.odds t=0))
    field_simp
    exact Or.inl (mul_comm _ _)
  have h0 : v 0 = 0 := by
    suffices v 0+v 2*0 = 0 by simpa using this
    apply lim_zero ((hj.const_mul (v 2)).const_add (v 0))
    intro t
    have g := L.odds_pos t
    field_simp
    have ee := e t
    rw [h5,h3] at ee
    linarith
  have h2 : v 2 = 0 := by
    have ee := e 0
    simpa [h5,h3,h0,ha.ne'] using ee
  have ev : v = 0 := by ext i; fin_cases i <;> simp [h0,h1,h2,h3,h4,h5]
  simp [ev] at hu

end Identification.Tail
