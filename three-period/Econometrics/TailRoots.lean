import Econometrics.ThreeRoots
import Econometrics.Bridge

noncomputable section
open Real Set Topology Filter
namespace Identification.Tail
open Link Quad Duo
variable {L : Link} {X : Fin 3 → ℝ} {p q A H x y s : ℝ} {w : Fin 6 → ℝ}

def lin (w : Fin 6 → ℝ) (x y s : ℝ) (f : ℝ → ℝ) (t : ℝ) :=
  w 0*f (t+x*s)+w 1*f t+w 2*f (t+y*s)

theorem lin_mode (h : pairing w (edge x y p s) = 0) (K t : ℝ) :
    lin w x y s (fun z => K*exp (p*z)) t = 0 := by
  simp [pairing_six,edge] at h
  simp only [lin,mul_add,exp_add]
  linear_combination K*exp (p*t)*h

variable {f g : ℝ → ℝ} {l : Filter ℝ} [l.NeBot]
theorem lin_root (ha : A ≠ 0)
    (h : ∀ z, Tendsto (fun t => f (t+z) / exp (p*t)) l (𝓝 (A*exp (p*z))))
    (he : Tendsto (fun t => lin w x y s f t / exp (p*t)) l (𝓝 0)) :
    pairing w (edge x y p s) = 0 := by
  have b := h 0
  simp only [add_zero,mul_zero,exp_zero,mul_one] at b
  have k := (((h (x*s)).const_mul (w 0)).add (b.const_mul (w 1))).add
    ((h (y*s)).const_mul (w 2))
  simp only [lin,add_div,mul_div_assoc] at he
  have ht := tendsto_nhds_unique k he
  simp [pairing_six,edge]
  apply mul_left_cancel₀ ha
  linear_combination ht

theorem product_small
    (hf : ∀ z, Tendsto (fun t => f (t+z)/exp (p*t)) l (𝓝 (A*exp (p*z))))
    (hl : Tendsto (fun t : ℝ => exp ((2*p-q)*t)) l (𝓝 0)) (a b : ℝ) :
    Tendsto (fun t => f (t+a)*f (t+b)/exp (q*t)) l (𝓝 0) := by
  have k := ((hf a).mul (hf b)).mul hl
  rw [mul_zero] at k
  apply k.congr'
  refine eventually_of_forall fun t => ?_
  simp only [sub_mul,show 2*p*t = p*t+p*t by ring,exp_sub,exp_add]
  field_simp

theorem next_root
    (hf : ∀ z, Tendsto (fun t => f (t+z)/exp (p*t)) l (𝓝 (A*exp (p*z))))
    (hl : Tendsto (fun t : ℝ => exp ((2*p-q)*t)) l (𝓝 0))
    (hg : ∀ z, Tendsto (fun t => (f (t+z)-g (t+z))/exp (q*t)) l (𝓝 (H*exp (q*z))))
    (hh : H ≠ 0) (hv : ∀ t, test w (f (t+x*s)) (f t) (f (t+y*s)) = 0)
    (he : ∀ t, lin w x y s g t = 0) : pairing w (edge x y q s) = 0 := by
  apply lin_root (f := fun z => f z-g z) hh hg
  have k := ((((product_small hf hl 0 (y*s)).const_mul (w 3)).add
    ((product_small hf hl (x*s) (y*s)).const_mul (w 4))).add
    ((product_small hf hl (x*s) 0).const_mul (w 5))).neg
  simp only [mul_zero,add_zero,neg_zero,add_zero] at k
  apply k.congr'
  refine eventually_of_forall fun t => ?_
  have e := hv t
  have u := he t
  simp only [test_eq,lin] at e u ⊢
  linear_combination (u - e) / exp (q*t)

theorem three_roots {r u v : ℝ} (hx : x < 0) (hy : 0 < y)
    (hr : r < u) (hu : u < v)
    (a : pairing w (edge x y r 1) = 0) (b : pairing w (edge x y u 1) = 0)
    (c : pairing w (edge x y v 1) = 0) : w 0=0 ∧ w 1=0 ∧ w 2=0 := by
  have eq (z : ℝ) (e : pairing w (edge x y z 1) = 0) :
      Rigidity.tri (-x) (y-x) (w 0) (w 1) (w 2) z = 0 := by
    simp [pairing_six,edge] at e
    apply mul_left_cancel₀ (exp_pos (z*x)).ne'
    rw [Rigidity.tri,mul_neg,exp_neg,mul_sub,exp_sub]
    field_simp
    linear_combination e
  exact Rigidity.tri_zero (Or.inl ⟨neg_pos.mpr hx,by linarith⟩) hr hu
    (eq _ a) (eq _ b) (eq _ c)

end Identification.Tail
