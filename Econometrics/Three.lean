import Econometrics.Link

/-! Exact nonidentification witness for the prefix (0,0,1). -/
noncomputable section
namespace Binary.Three
open Real

def weightsA : Fin 3 → ℝ :=
  ![15051579552705696, 21139589192308860, 5693289894263895]
def weightsB : Fin 4 → ℝ :=
  ![28369928795511842, 1422912208477274, 7559342233948505, 4532275401340830]
def atomsA : Fin 3 → ℝ := ![1/8, 1/5, 6]
def atomsB : Fin 4 → ℝ := ![1/8, 1/5, 1/2, 10]
def mass : ℝ := 41884458639278451

def valid {n : ℕ} (w x : Fin n → ℝ) : Prop :=
  (∀ k, 0 < w k / mass ∧ 0 < x k) ∧ (∑ k, w k / mass) = 1

theorem valid_a : valid weightsA atomsA := by
  constructor
  · intro k
    fin_cases k <;> norm_num [weightsA, atomsA, mass]
  · norm_num [Fin.sum_univ_succ, weightsA, mass]

theorem valid_b : valid weightsB atomsB := by
  constructor
  · intro k
    fin_cases k <;> norm_num [weightsB, atomsB, mass]
  · norm_num [Fin.sum_univ_succ, weightsB, mass]

def three {n : ℕ} (w x : Fin n → ℝ) (β : ℝ) (i : Fin 3) (j : Fin 2) :=
  ∑ k, (w k / mass) * pair (link 2 (log (x k))) i *
    (link 2 (log (x k) + β))^j.val *
    (1 - link 2 (log (x k) + β))^(1-j.val)

theorem different_slopes : Real.log (7/23) ≠ Real.log (4/13) := by
  intro he
  have := congrArg Real.exp he
  rw [Real.exp_log (by norm_num : (0:ℝ) < 7/23),
    Real.exp_log (by norm_num : (0:ℝ) < 4/13)] at this
  norm_num at this

/- All six distinct path probabilities, hence all eight ordered paths, agree. -/
set_option maxHeartbeats 4000000 in
theorem collision (i : Fin 3) (j : Fin 2) :
    three weightsA atomsA (log (7/23)) i j =
    three weightsB atomsB (log (4/13)) i j := by
  have he (x : ℝ) (hx : 0 < x) := Real.exp_log hx
  fin_cases i <;> fin_cases j <;>
    norm_num [three, Fin.sum_univ_succ, weightsA, weightsB, atomsA, atomsB,
      mass, link, pair, Real.exp_add, he _ (by norm_num : (0:ℝ) < 1/8),
      he _ (by norm_num : (0:ℝ) < 1/5), he _ (by norm_num : (0:ℝ) < 1/2),
      he _ (by norm_num : (0:ℝ) < 6), he _ (by norm_num : (0:ℝ) < 10),
      he _ (by norm_num : (0:ℝ) < 7/23), he _ (by norm_num : (0:ℝ) < 4/13),
      prob, total, num, den]

end Binary.Three
