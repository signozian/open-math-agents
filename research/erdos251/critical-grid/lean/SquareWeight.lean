import WeightSlopes

/-!
A normalized inverse-square potential has summable translates over
an arithmetic grid. The transition point where the omission child
first leaves the flat part determines the largest local coefficient.
-/
noncomputable section
namespace Limit251
open Set

def psi (x : ℝ) : ℝ := if x < 0 then 0 else if x ≤ 1 then 1 else 9/(x+2)^2

variable {x r : ℝ}

theorem psi_pos (x : ℝ) : 0 ≤ psi x := by
  unfold psi
  split_ifs <;> positivity

theorem psi_le (x : ℝ) : psi x ≤ 1 := by
  unfold psi
  split_ifs
  · norm_num
  · exact le_rfl
  · next a b =>
      have h : 1 < x := lt_of_not_ge b
      have : 0 < x := by linarith
      rw [div_le_one (by positivity)]
      nlinarith

theorem psi_unit (a : 0 ≤ x) (h : x ≤ 1) : psi x = 1 := by
  rw [psi,if_neg a.not_gt,if_pos h]

theorem psi_tail (h : 1 ≤ x) : psi x = 9/(x+2)^2 := by
  rcases h.eq_or_lt with h|h
  · rw [← h]
    norm_num [psi]
  · rw [psi,if_neg (by linarith : ¬ x<0),if_neg h.not_ge]

theorem psi_diff (p : 0 < r) (q : r < 1) (a : 1 ≤ x) :
    psi x - psi (x/r) = leftSide r x := by
  have h : 1 ≤ x/r := (one_le_div p).mpr (q.le.trans a)
  have z : 0 < x := by linarith
  rw [psi_tail a,psi_tail h,leftSide]
  congr 1
  rw [show x/r+2 = (x+2*r)/r by field_simp]
  field_simp

theorem psi_ratio (p : 0 < r) (a : 1+2*r ≤ x) :
    rightSide r x * psi ((x-1)/(2*r)) = leftSide r x := by
  have b : 1 ≤ (x-1)/(2*r) := (one_le_div (by positivity)).mpr (by linarith)
  have u : 0 < x := by linarith
  have e : 0 < x+(4*r-1) := by linarith
  rw [psi_tail b,rightSide,leftSide,
    show (x-1)/(2*r)+2 = (x+(4*r-1))/(2*r) by field_simp; ring]
  field_simp
  ring

theorem join_value (p : 0 < r) : rightSide r (1+2*r) = boost r := by
  have a := psi_ratio p (le_refl (1+2*r))
  rw [show (1+2*r-1)/(2*r) = 1 by field_simp; ring,psi_unit (by norm_num) le_rfl,mul_one] at a
  exact a

theorem psi_rule (p : 0 < r) (q : r < 1) (x : ℝ) :
    psi (x/r) + boost r * psi ((x-1)/(2*r)) ≤ psi x := by
  by_cases a : 1 ≤ x
  · rw [add_comm,← le_sub_iff_add_le,psi_diff p q a]
    by_cases b : x ≤ 1+2*r
    · have l := div_nonneg (sub_nonneg.mpr a) (by positivity : 0 ≤ 2*r)
      have u : (x-1)/(2*r) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      rw [psi_unit l u,mul_one]
      exact left_anti p q a (by change 1 ≤ 1+2*r; linarith) b
    · have l : 1+2*r ≤ x := by linarith
      have u := right_mono p q (by change 1 ≤ 1+2*r; linarith) a l
      rw [join_value p] at u
      exact (mul_le_mul_of_nonneg_right u (psi_pos _)).trans_eq (psi_ratio p l)
  · have m : psi ((x-1)/(2*r)) = 0 := by
      rw [psi,if_pos (div_neg_of_neg_of_pos (by linarith) (by positivity))]
    rw [m,mul_zero,add_zero]
    by_cases k : 0 ≤ x
    · rw [psi_unit k (by linarith)]
      exact psi_le _
    · have n : x/r < 0 := div_neg_of_neg_of_pos (lt_of_not_ge k) p
      rw [psi,if_pos n]
      exact psi_pos _

theorem psi_sharp (p : 0 < r) (q : r < 1) {w : ℝ}
    (test : ∀ x : ℝ, psi (x/r) + w*psi ((x-1)/(2*r)) ≤ psi x) :
    w ≤ boost r := by
  have h := test (1+2*r)
  rw [show (1+2*r-1)/(2*r) = 1 by field_simp; ring,
    psi_unit (by norm_num) le_rfl,mul_one,add_comm,← le_sub_iff_add_le,
    psi_diff p q (by linarith : 1 ≤ 1+2*r)] at h
  exact h

end Limit251
#print axioms Limit251.psi_rule
#print axioms Limit251.psi_sharp
