import FirstBands

/-!
The finite integer survey is the only additional hypothesis.
Neither a rationality hypothesis nor a condition on the multiplier
horizon is used, beyond its positivity.
-/
noncomputable section
namespace Average251
open Finset Remote251 Erase251 Zero251 Limit251
open Classical

variable {n D : ℕ}

set_option exponentiation.threshold 7500 in
theorem expense_room :
    (2:ℝ)^14*(8/2^7235)+(16*(1/2^7400)+16*(1/2^7400)) < 1/2^7200 := by
  have z : (1:ℝ)/2^7400 ≤ 1/2^7235 :=
    one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by decide))
  have q : (2:ℝ)^18/2^7235 < 1/2^7200 := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity),← pow_add,one_mul]
    exact pow_lt_pow_right₀ (by norm_num) (by decide)
  apply lt_of_le_of_lt _ q
  rw [show (8:ℝ)/2^7235=8*(1/2^7235) by rw [mul_one_div],
      show (2:ℝ)^18/2^7235=2^18*(1/2^7235) by rw [mul_one_div]]
  linarith only [z, show (0:ℝ) ≤ 1/2^7235 by positivity]

theorem due_tail (h : 2^32 ≤ n) (s : Finset ℕ) (l : ∀ i ∈ s, 14592 ≤ i) :
    (∑ i ∈ s, due n i) ≤ 16*(1/2^7400)+16*(1/2^7400) := by
  rw [← sum_filter_add_sum_filter_not s (fun k => k ≤ 45056)]
  apply add_le_add
  · apply le_trans (sum_le_sum (fun k hk =>
      due_middle h (l k (mem_filter.mp hk).1) (mem_filter.mp hk).2))
    refine (sum_decay _ (by norm_num) (by norm_num) (by decide : 100 ≤ 14592)
      (fun k hk => l k (mem_filter.mp hk).1)).trans ?_
    exact mul_le_mul_of_nonneg_left middle_seed (by norm_num)
  · apply le_trans (sum_le_sum (fun k hk =>
      due_large (by omega : 32 ≤ n) (le_of_not_ge (mem_filter.mp hk).2)))
    refine (sum_decay _ (by norm_num) (by norm_num) (by decide : 100 ≤ 45056)
      (fun _ hk => le_of_not_ge (mem_filter.mp hk).2)).trans ?_
    exact mul_le_mul_of_nonneg_left upper_seed (by norm_num)

theorem due_all (g : Measured) (h : 2^32 ≤ n) (s : Finset ℕ) :
    (∑ i ∈ s, due n i) < 1/2^7200 := by
  rw [← sum_filter_add_sum_filter_not s (fun k => k ≤ 14592)]
  apply lt_of_le_of_lt _ expense_room
  apply add_le_add
  · let F := s.filter (fun k => k ≤ 14592)
    have l : F ⊆ range (2^14) := fun i hi =>
      mem_range.mpr (lt_of_le_of_lt (mem_filter.mp hi).2 (by decide : 14592 < 2^14))
    have a : F.card ≤ 2^14 := (card_le_card l).trans (card_range _).le
    have b := sum_le_card_nsmul F (due n) (8/2^7235)
      (fun _ hi => due_small g h (mem_filter.mp hi).2)
    rw [nsmul_eq_mul] at b
    exact b.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast a) (by positivity))
  · exact due_tail h _ (fun _ hk => le_of_not_ge (mem_filter.mp hk).2)

theorem reciprocal_sum (g : Measured) (h : 2^32 ≤ n) :
    (∑ A ∈ (range n).powerset, bill n A) < 1/2^7200 := by
  have z := due_all g h ((range n).powerset.image (rankBits n))
  unfold due binSet at z
  rw [sum_fiberwise_of_maps_to (fun _ a => mem_image_of_mem (rankBits n) a)] at z
  exact z

theorem uniform_average (g : Measured) (h : 2^32 ≤ n) (p : 0 < D) :
    average n D < 1/2^7200 :=
  (average_le p (prefix_pos (by omega) le_rfl)).trans_lt (reciprocal_sum g h)

end Average251
#print axioms Average251.expense_room
#print axioms Average251.due_tail
#print axioms Average251.reciprocal_sum
#print axioms Average251.uniform_average
