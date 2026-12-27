import LowCostGrid

/-!
A large cost is paid from the stronger profile. Applying the two
estimates separately at the same odd part gives one family bound.
-/
noncomputable section
namespace Average251
open Finset Remote251 Erase251 Zero251 Limit251
open Classical

variable {n k : ℕ} {F : Finset (Finset ℕ)}

theorem high_cost_rate (h : 32 ≤ n)
    (s : onList n F) (b : Ceiling n k F) (u : Unison n F)
    (c : ∀ A ∈ F, 10752 < cost (refSum n) A) :
    (∑ A ∈ F, weight (refSum n) A) ≤ rate k 7235 := by
  have high : (2:ℝ)^15500 * (∑ A ∈ F, weight (refSum n) A) ≤ 2^11 * 2^k := by
    apply le_trans _ (ceiling_grid h b u s)
    rw [mul_sum]
    apply sum_le_sum
    intro A ha
    have d := exp_cost.trans (Real.exp_le_exp.mpr (c A ha).le)
    exact (mul_le_mul_of_nonneg_right d (weights_ok h s ha)).trans
      (cost_gain (prefix_pos h le_rfl) (s A ha))
  have z := le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by decide : 11+7235 ≤ 15500))
    (sum_nonneg (fun _ a => weights_ok h s a))) high
  rw [pow_add,mul_assoc] at z
  rw [rate,le_div_iff₀ (by positivity),mul_comm]
  exact le_of_mul_le_mul_left z (by positivity)

theorem light_heavy (g : Measured) (hn : 2^32 ≤ n) (r : k ≤ 14592)
    (s : onList n F) (b : Ceiling n k F) (u : Unison n F) :
    (∑ A ∈ F, weight (refSum n) A) ≤ 2 * rate k 7235 := by
  let P := fun A => cost (refSum n) A ≤ 10752
  rw [two_mul,← sum_filter_add_sum_filter_not F P]
  apply add_le_add
  · exact light_rate g hn r (fun A h => s A (mem_filter.mp h).1)
      (fun A h => b A (mem_filter.mp h).1)
      (fun A h E w => u A (mem_filter.mp h).1 E (mem_filter.mp w).1)
      (fun _ h => (mem_filter.mp h).2)
  · exact high_cost_rate (by omega : 32 ≤ n) (fun A h => s A (mem_filter.mp h).1)
      (fun A h => b A (mem_filter.mp h).1)
      (fun A h E w => u A (mem_filter.mp h).1 E (mem_filter.mp w).1)
      (fun _ h => lt_of_not_ge (mem_filter.mp h).2)

end Average251
#print axioms Average251.high_cost_rate
#print axioms Average251.light_heavy
