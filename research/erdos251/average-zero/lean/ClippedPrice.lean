import FirstMultiplier

/-!
When the next excess is small, charging the full height ratio is
possible. Cap it at one sixteenth to obtain a valid global price.
-/
noncomputable section
namespace Average251
open Finset Remote251 Erase251 Zero251 Limit251
open Classical

def fee (r : ℝ) := min r (1/16)

variable {r y : ℝ} {i n : ℕ} {A : Finset ℕ}

theorem fee_small (p : 0 < r) (h : r ≤ 1/16) :
    (1-r)/(1+2*r) ≤ (1-r)*boost r := by
  have a : 0 ≤ 6-37*r-206*r^2-316*r^3-72*r^4 := by
    linarith only [h,pow_le_pow_left₀ p.le h 2, pow_le_pow_left₀ p.le h 3,
      pow_le_pow_left₀ p.le h 4]
  have z : 0 ≤ 1-r := by linarith only [h]
  unfold boost leftSide
  field_simp
  linarith only [mul_nonneg (mul_nonneg p.le z) a]

theorem fee_large (p : 0 < r) (h : 1/16 ≤ r) (q : r < 1) :
    (1-r)/(1+2*r) ≤ (1-1/16)*boost r := by
  have a : 0 ≤ 56*r^4+1276*r^3+686*r^2+141*r-9 := by
    linarith only [h,pow_le_pow_left₀ (by norm_num) h 2,
      show 0 ≤ 56*r^4+1276*r^3 by positivity]
  unfold boost leftSide
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr q.le) a]

theorem clip_gain (p : 0 < r) (q : r < 1) :
    Real.exp (fee r)*((1-r)/(1+2*r)) ≤ boost r := by
  have base : (1-r)/(1+2*r) ≤ (1-fee r)*boost r := by
    rcases le_total r (1/16) with h|h
    · rw [fee,min_eq_left h]
      exact fee_small p h
    · rw [fee,min_eq_right h]
      exact fee_large p h q
  have a : 1-fee r ≤ Real.exp (-(fee r)) := by
    linarith only [Real.add_one_le_exp (-(fee r))]
  have b := base.trans (mul_le_mul_of_nonneg_right a (boost_pos p q).le)
  rw [Real.exp_neg,inv_mul_eq_div,le_div_iff₀ (Real.exp_pos _),mul_comm] at b
  exact b

def cost (y : ℝ) (A : Finset ℕ) := ∑ i ∈ A, fee (ratio y i)

theorem cost_gain (h : 0 < base y n) (s : A ⊆ range n) :
    Real.exp (cost y A)*weight y A ≤ mass y A := by
  unfold cost weight mass
  rw [Real.exp_sum,← prod_mul_distrib]
  apply prod_le_prod
  · intro j hj
    have b := base_pos h (show j+1 ≤ n from mem_range.mp (s hj))
    exact mul_nonneg (Real.exp_pos _).le
      (odds_pos (base_pos b (Nat.le_succ j)) b (base_lt _ _)).le
  · intro j hj
    have b := base_pos h (show j+1 ≤ n from mem_range.mp (s hj))
    have a := base_pos b (Nat.le_succ j)
    have e : odds (base y j) (base y (j+1)) = (1-ratio y j)/(1+2*ratio y j) := by
      unfold odds ratio
      field_simp
    rw [e]
    exact clip_gain (ratio_bounds b).1 (ratio_bounds b).2

end Average251
#print axioms Average251.clip_gain
#print axioms Average251.cost_gain
