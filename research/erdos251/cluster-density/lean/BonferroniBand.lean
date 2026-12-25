import Mathlib.Tactic

/-!
Positive upper truncation on one band, with a pointwise bound for
the simultaneous error of two truncations. The two hit counts may
depend on one another in any way.
-/
noncomputable section
namespace Density251
open Finset

def upper (m n : ℕ) : ℝ := ∑ j ∈ range (m+1), (-1:ℝ)^j * n.choose j
def blank (n : ℕ) : ℝ := if n = 0 then 1 else 0

@[simp] theorem upper_zero (m : ℕ) : upper m 0 = 1 := by
  rw [upper,sum_eq_single_of_mem 0 (by simp)]
  · simp
  · intro i _ hi
    simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hi)]

theorem upper_succ (m n : ℕ) (hm : Even m) : upper m (n+1) = n.choose m := by
  have eq := Int.alternating_sum_range_choose_eq_choose (n := n) (m := m)
  rw [hm.neg_one_pow, one_mul] at eq
  unfold upper
  exact_mod_cast eq

theorem bounds (m n : ℕ) (hm : Even m) :
    0 ≤ blank n ∧ blank n ≤ upper m n ∧ upper m n ≤ 2^n := by
  cases n with
  | zero => simp [blank]
  | succ n =>
    rw [upper_succ m n hm]
    refine ⟨by simp [blank],by simp [blank],?_⟩
    exact_mod_cast (Nat.choose_le_two_pow n m).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ n))

theorem small_exact (m n : ℕ) (hm : Even m) (hn : n ≤ m) : upper m n = blank n := by
  cases n with
  | zero => simp [blank]
  | succ n => simp [blank,upper_succ m n hm,Nat.choose_eq_zero_of_lt (show n < m by omega)]

theorem pair_error (m n l : ℕ) (hm : Even m) :
    0 ≤ upper m n * upper m l - blank n * blank l ∧
    (2:ℝ)^(m+1) * (upper m n * upper m l - blank n * blank l) ≤ 8^n + 8^l := by
  obtain ⟨p,b,u⟩ := bounds m n hm
  obtain ⟨q,c,v⟩ := bounds m l hm
  refine ⟨sub_nonneg.mpr (mul_le_mul b c q (p.trans b)),?_⟩
  by_cases h : max n l ≤ m
  · rw [small_exact m n hm (le_max_left _ _ |>.trans h),
      small_exact m l hm (le_max_right _ _ |>.trans h),sub_self,mul_zero]
    positivity
  · have size : m+1+n+l ≤ 3*max n l := by omega
    calc
      _ ≤ (2:ℝ)^(m+1)*(2^n * 2^l) :=
        mul_le_mul_of_nonneg_left
          ((sub_le_self _ (mul_nonneg p q)).trans (mul_le_mul u v (q.trans c) (by positivity)))
          (by positivity)
      _ ≤ (2:ℝ)^(3*max n l) := by
        rw [← pow_add,← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      _ = (8:ℝ)^max n l := by rw [pow_mul]; norm_num
      _ ≤ _ := by
        rcases le_total n l with h'|h'
        · rw [max_eq_right h']; exact le_add_of_nonneg_left (by positivity)
        · rw [max_eq_left h']; exact le_add_of_nonneg_right (by positivity)

end Density251
#print axioms Density251.small_exact
#print axioms Density251.pair_error
