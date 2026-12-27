import AnchorBands

/-!
The two geometric tails leave room for a bound of two to the
minus 1024, without the large measured survey.
-/
noncomputable section
namespace Average251
open Finset Remote251 Erase251 Zero251 Limit251
open Classical

variable {n i k : ℕ}

theorem second_seed : decay (2/3) 2048 ≤ 1/(2:ℝ)^1053 := by
  have u : (2/3:ℝ)^(12*170)*2^(7*170) ≤ 1 := by
    rw [pow_mul,pow_mul,← mul_pow]
    exact pow_le_one₀ (by positivity) (by norm_num)
  have a : (2:ℝ)^32*((2048:ℝ)+1)^4 ≤ 2^96 := by norm_num
  have b := mul_le_mul a
    (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 2/3)
      (by norm_num) (by decide : 12*170 ≤ 2048)) (by positivity) (by positivity)
  rw [decay,le_div_iff₀ (by positivity)]
  rw [show ((2048:ℕ):ℝ) = 2048 by norm_num]
  apply le_trans (mul_le_mul_of_nonneg_right b (by positivity))
  rw [mul_comm ((2:ℝ)^96), mul_assoc,← pow_add]
  exact le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by decide : 96+1053 ≤ 7*170))
    (by positivity)) u

theorem restricted_tail (hn : 42000000000000000 ≤ n)
    (i : ℕ) (s : Finset ℕ) (l : ∀ j ∈ s, 2048 ≤ j) :
    (∑ j ∈ s, reservedDue n i j) ≤ 16*(1/2^1053)+16*(1/2^1053) := by
  have h : 32 ≤ n := by omega
  apply le_trans (sum_le_sum (fun j _ => sub_due h i j))
  rw [← sum_filter_add_sum_filter_not s (fun j => j ≤ 45056)]
  apply add_le_add
  · have w (j : ℕ) (hj : j ∈ s.filter (fun j => j ≤ 45056)) :
        due n j ≤ decay (2/3) j := by
      have lb := l j (mem_filter.mp hj).1
      apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^j)
      exact (cost_by_band h j).trans ((mul_le_mul_of_nonneg_left
        (middle_range (by omega : 2^32 ≤ n) (by omega) (mem_filter.mp hj).2
          (bin_inside n j) (bin_ceiling n j))
        (by norm_num)).trans (middle_compare j))
    apply le_trans (sum_le_sum w)
    refine (sum_decay _ (by norm_num) (by norm_num) (by decide : 100 ≤ 2048)
      (fun j hj => l j (mem_filter.mp hj).1)).trans ?_
    exact mul_le_mul_of_nonneg_left second_seed (by norm_num)
  · apply le_trans (sum_le_sum (fun j hj =>
      due_large h (le_of_not_ge (mem_filter.mp hj).2)))
    refine (sum_decay _ (by norm_num) (by norm_num) (by decide : 100 ≤ 45056)
      (fun _ hj => le_of_not_ge (mem_filter.mp hj).2)).trans ?_
    exact mul_le_mul_of_nonneg_left (upper_seed.trans
      (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by decide)))) (by norm_num)

set_option exponentiation.threshold 2048 in
theorem room_second :
    (2:ℝ)^12*(6/2^1053)+(16*(1/2^1053)+16*(1/2^1053)) < 1/2^1024 := by
  have q : (2:ℝ)^15/2^1053 < 1/2^1024 := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity),← pow_add,one_mul]
    exact pow_lt_pow_right₀ (by norm_num) (by decide)
  apply lt_of_le_of_lt _ q
  rw [show (6:ℝ)/2^1053=6*(1/2^1053) by rw [mul_one_div],
      show (2:ℝ)^15/2^1053=2^15*(1/2^1053) by rw [mul_one_div]]
  linarith only [show (0:ℝ) ≤ 1/2^1053 by positivity]

theorem reserved_total (s : Anchor i) (hn : 42000000000000000 ≤ n) (J : Finset ℕ) :
    (∑ j ∈ J, reservedDue n i j) < 1/2^1024 := by
  rw [← sum_filter_add_sum_filter_not J (fun j => j ≤ 2048)]
  apply lt_of_le_of_lt _ room_second
  apply add_le_add
  · let F := J.filter (fun j => j ≤ 2048)
    have l : F ⊆ range (2^12) := fun j hj =>
      mem_range.mpr (lt_of_le_of_lt (mem_filter.mp hj).2 (by decide : 2048 < 2^12))
    have a : F.card ≤ 2^12 := (card_le_card l).trans (card_range _).le
    have b := sum_le_card_nsmul F (reservedDue n i) (6/2^1053)
      (fun _ hj => charge_locked s hn (mem_filter.mp hj).2)
    rw [nsmul_eq_mul] at b
    exact b.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast a) (by positivity))
  · exact restricted_tail hn i _ (fun _ hj => le_of_not_ge (mem_filter.mp hj).2)

end Average251
#print axioms Average251.second_seed
#print axioms Average251.restricted_tail
#print axioms Average251.reserved_total
