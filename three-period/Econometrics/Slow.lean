import Econometrics.TailRoots

noncomputable section
open Real Set Topology Filter
namespace Identification.Tail
open Link Quad Duo
variable {L : Link} {X : Fin 3 → ℝ} {p q A H x y s : ℝ} {w : Fin 6 → ℝ}

theorem quotient_limit {f g h : ℝ → ℝ} {r k : ℝ} {l : Filter ℝ}
    (hf : Tendsto f l (𝓝 r)) (hg : Tendsto g l (𝓝 k)) (hk : k ≠ 0)
    (he : ∀ t, f t = h t*g t) : Tendsto h l (𝓝 (r/k)) := by
  apply (hf.div hg hk).congr'
  filter_upwards [hg.eventually (eventually_ne_nhds hk)] with t ht
  exact (div_eq_iff ht).mpr (he t)

theorem left_small {r : ℝ} (hr : 0 < r) :
    Tendsto (fun t => exp (r*t)) atBot (𝓝 0) :=
  tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hr)

namespace Bridge
variable (B : Bridge L p q A H)

theorem low_res (T : Ends L p q A H) (hl : q < 2*p) (hu : 0 < B.u) :
    Tendsto (fun t => (L.odds t-A*exp (p*t))/exp (q*t)) atBot (𝓝 (-B.v*H/B.u)) := by
  have hx := left_small T.hp
  have hy := left_small (sub_pos.mpr hl)
  have hh := (((hy.const_mul (B.d*A^2)).sub (hx.const_mul (B.d*A*H))).const_add (-B.v*H))
  have hk := tendsto_const_nhds (x := B.u) |>.sub (hx.const_mul (B.d*A))
  simp only [mul_zero,sub_zero,add_zero] at hh hk
  apply quotient_limit hh hk hu.ne'
  intro t
  simp only [sub_mul,show 2*p*t = p*t+p*t by ring,exp_sub,exp_add]
  field_simp
  linear_combination -(B.eqn t)

theorem slow_extra (T : Ends L p q A H) (hl : q < 2*p) (hu : 0 < B.u) (hv : B.v ≠ 0) : Extra L q := by
  intro x y s w h
  exact next_root (g := fun t => A*exp (p*t)) (at_neg T.lo) (left_small (sub_pos.mpr hl))
    (at_neg (f := fun t => L.odds t-A*exp (p*t)) (B.low_res T hl hu))
    (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hv) T.hh.ne') hu.ne')
    h (lin_mode (edge_zero T h).1 A)
end Bridge

end Identification.Tail
