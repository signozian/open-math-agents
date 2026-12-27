import PrefixFamily

/-!
Two points of the prefix polynomial give bounds on any family
having a prescribed maximum number of retained labels.
-/
noncomputable section
namespace Average251
open Finset Remote251 Erase251 Zero251 Limit251
open Classical

variable {n i t : ℕ}

theorem zero_height (n : ℕ) : base (refSum n) 0 ≤ 400 :=
  (prefix_high n 0).trans (by norm_num)

theorem part_three (h : 32 ≤ n) (l : i ≤ n) :
    partition (refSum n) (3/4) i ≤ 16 := by
  let y := refSum n
  have a := prefix_pos h l
  have b := prefix_pos h (Nat.zero_le _)
  have d : (∏ j ∈ range i, defect (base y (j+1)/base y j)) ≤ 1 := by
    apply prod_le_one
    · intro j hj
      have x : 0 < base y (j+1) := base_pos a (mem_range.mp hj)
      have u := base_pos x (Nat.le_succ j)
      have v := loss_at (div_pos x u) ((div_lt_iff₀ u).mpr (base_lt y j))
      exact le_trans (by positivity) v
    · intro j _
      unfold defect
      exact sub_le_self _ (by positivity)
  have u := (loss_product a).trans (mul_le_of_le_one_right (by positivity) d)
  have v := u.trans (pow_le_pow_left₀ b.le (zero_height n) 3)
  have w := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) (prefix_half h l) 3
  have t' := mul_le_mul_of_nonneg_left w
    (show 0 ≤ partition (refSum n) (3/4) i ^ 8 by positivity)
  apply le_of_pow_le_pow_left₀ (n:=8) (by decide) (by norm_num)
  linarith only [v,t']

theorem part_two (h : 32 ≤ n) (l : i ≤ n) :
    partition (refSum n) (1/2) i ≤ 32*(3/4)^i := by
  have a := prefix_pos h l
  have u := (half_product a).trans
    (mul_le_mul_of_nonneg_left (zero_height n) (by positivity))
  have w := mul_le_mul_of_nonneg_left (prefix_half h l)
    (sq_nonneg (partition (refSum n) (1/2) i))
  apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
  rw [mul_pow,← pow_mul,mul_comm i]
  linarith only [u,w,show 0 ≤ (3/4:ℝ)^(2*i) by positivity]

theorem keep_cut {F : Finset (Finset ℕ)} {z : ℝ} (h : 32 ≤ n) (l : i ≤ n)
    (p : 0 < z) (q : z ≤ 1)
    (ok : ∀ E ∈ F, E ⊆ range i ∧ kept E i ≤ t) :
    (∑ E ∈ F, weight (refSum n) E) ≤ (1/z)^t * partition (refSum n) z i := by
  rw [one_div,inv_pow,inv_mul_eq_div,le_div_iff₀ (by positivity),sum_mul]
  have a := prefix_pos h l
  have sub : F ⊆ (range i).powerset := fun E he => mem_powerset.mpr (ok E he).1
  unfold partition
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun E he _ =>
    mul_nonneg (weight_pos a (mem_powerset.mp he)).le (pow_nonneg p.le _)))
  exact sum_le_sum fun E he => mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one p.le q (ok E he).2) (weight_pos a (ok E he).1).le

end Average251
#print axioms Average251.part_three
#print axioms Average251.part_two
#print axioms Average251.keep_cut
