import Econometrics.ThreeLower
import Econometrics.DesignRules

noncomputable section
open Real MeasureTheory
namespace Identification.Quad
open Link
variable {h : ℝ}

theorem repeated_fails (hh : 0 < h) (hne : h ≠ 1) (X : Fin 3 → ℝ)
    (he : X 0 = X 1) : ¬ (model hh).Identifies X := by
  by_cases hc : X 2 = X 0
  · exact (model hh).constant_fails X (X 0) (by intro i; fin_cases i <;> simp [he,hc])
  intro hi
  obtain ⟨w,hw⟩ := tangent (four_mixed _ he) hi 1
  let v : Fin 6 → ℝ := ![w 0,0,w 1,w 2,0,w 3]
  have hv (a : ℝ) : pairing v ((model hh).cell X 1 a ∘ six) = 0 := by
    convert hw.vanish a using 1
    rw [pairing_six]
    have h4 (z : Fin 4 → ℝ) : pairing w z =
        w 0*z 0+(w 1*z 1+(w 2*z 2+w 3*z 3)) := by
      simp only [pairing,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
      rfl
    rw [h4]
    change w 0*_ + (0*_ + (w 1*_ + (w 2*_ + (0*_ + w 3*_)))) = _
    simp only [zero_mul,zero_add]; rfl
  have hq := score_zero hh X v hv
  rw [← he,sub_self,exp_zero] at hq
  let t := exp (X 2-X 0)
  have ht : t ≠ 1 := by
    exact fun e => hc (sub_eq_zero.mp (Real.exp_injective (e.trans exp_zero.symm)))
  change ∀ z, 0 < z → Q h 1 t (w 0) (1*0) (t*w 1) (1*t*w 2) (t*0) (1*w 3) z = 0 at hq
  obtain ⟨a,b,c,d,_⟩ := relation hh hne zero_lt_one (show 0 < t from exp_pos _) hq
  have tt : t ≠ 0 := (exp_pos _).ne'
  simp [A,B,tt,sub_ne_zero.mpr ht] at c d
  simp [c,d,tt] at a b
  have h0 : w = 0 := by ext i; fin_cases i <;> simp [a,b,c,d]
  have hu := hw.unit
  simp [h0] at hu

theorem no_three (hh : 0 < h) (hne : h ≠ 1) : ¬ (model hh).Possible 3 := by
  rintro ⟨X,hi⟩
  let Z := X ∘ Tuple.sort X
  have hZ : (model hh).Identifies Z := permute hi (Tuple.sort X)
  have hm : Monotone Z := Tuple.monotone_sort X
  rcases (hm (show (0 : Fin 3) ≤ 1 by decide)).eq_or_lt with h | h
  · exact repeated_fails hh hne Z h hZ
  rcases (hm (show (1 : Fin 3) ≤ 2 by decide)).eq_or_lt with e | e
  · let p : Equiv.Perm (Fin 3) := Equiv.swap 0 2
    apply repeated_fails hh hne (Z ∘ p) _ (permute hZ p)
    change Z 2 = Z 1
    exact e.symm
  · exact distinct_fails hh hne Z h e hZ

def design4 : Fin 4 → ℝ := ![0,0,1,1]
def outcome4 (i j : Fin 3) : Outcome 4 :=
  ![decide (1 ≤ i.val), decide (2 ≤ i.val), decide (1 ≤ j.val), decide (2 ≤ j.val)]

theorem path4 (hh : 0 < h) (a b : ℝ) (i j : Fin 3) :
    (model hh).cell design4 b a (outcome4 i j) =
    Binary.pair (Binary.link h a) i * Binary.pair (Binary.link h (a+b)) j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [model,cell, Fin.prod_univ_succ, design4, outcome4, bern, Binary.pair] <;> ring

theorem four_suffices (hh : 0 < h) : (model hh).Identifies design4 := by
  rw [identifies_iff]
  intro b c μ ν hμ hν he
  apply Binary.four_period_identification hh b c μ ν
  intro i j
  simpa only [law, path4, Binary.pathProbability] using he (outcome4 i j)

/-- Exact minimum over *all* real scalar designs, not just a given prefix. -/
theorem minimum_four (hh : 0 < h) (hne : h ≠ 1) : (model hh).Minimum 4 :=
  sharp (no_three hh hne) ⟨_, four_suffices hh⟩

theorem minimum_logistic : (model (show (0:ℝ)<1 from zero_lt_one)).Minimum 2 := by
  rw [minimum_two_iff]
  refine ⟨1,0,one_pos,?_⟩
  intro z
  change Binary.link 1 z / (1-Binary.link 1 z) = _
  rw [Binary.link_odds zero_lt_one]
  simp [Binary.odds, Binary.num, Binary.den, ne_of_gt (show 0 < 1+exp z by positivity)]
end Identification.Quad
