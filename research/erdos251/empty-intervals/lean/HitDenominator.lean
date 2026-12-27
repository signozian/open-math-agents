import ReservedCriterion
import FirstBands
import PrefixTranslation

/-!
A hit in the short multiplier range has a unique rational center.
It is the center of the least doubled-radius multiplier, so its
reduced denominator divides every multiplier giving a hit.
-/
noncomputable section
namespace Interval251
open Finset Remote251 Erase251 Zero251 Limit251 Average251
open Classical

variable {A E : Finset ℕ} {m n L U k j : ℕ}

theorem radial (n : ℕ) : (2:ℝ)^n * radius n = 1 := by
  rw [radius,mul_one_div,div_self (by positivity)]

theorem small_sum (p : 0 < m) (q : m ≤ 2^n) (v : Hit n m A) :
    (m:ℝ)*radius n ≤ 1 ∧ (first n A:ℝ)*radius n ≤ 1 := by
  have t : (m:ℝ)*radius n ≤ 1 := (mul_le_mul_of_nonneg_right
    (by exact_mod_cast q : (m:ℝ) ≤ 2^n) (radius_pos n).le).trans (radial n).le
  exact ⟨t,(mul_le_mul_of_nonneg_right (by exact_mod_cast first_hit p v :
    (first n A:ℝ) ≤ m) (radius_pos n).le).trans t⟩

theorem same_fraction (p : 0 < m) (q : m ≤ 2^n) {a : ℤ}
    (v : |(m:ℝ)*truncated A (2*n)-a| ≤ radius n/8) :
    (m:ℝ)*aim n A = a := by
  obtain ⟨u,w⟩ := small_sum p q (A:=A) ⟨a,v⟩
  have z := mul_le_mul_of_nonneg_left (distance_to_aim n A) (Nat.cast_nonneg (α:=ℝ) m)
  obtain ⟨b,e⟩ := aim_cleared n A
  have c := first_pos n A
  have a₁ := mul_le_mul_of_nonneg_left (abs_le.mp v).1 (Nat.cast_nonneg (α:=ℝ) (first n A))
  have a₂ := mul_le_mul_of_nonneg_left (abs_le.mp v).2 (Nat.cast_nonneg (α:=ℝ) (first n A))
  have z₀ := mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (Nat.cast_nonneg (α:=ℝ) (first n A))
  have z₁ := mul_le_mul_of_nonneg_left (neg_le_abs (truncated A (2*n)-aim n A)) z₀
  have z₂ := mul_le_mul_of_nonneg_left (le_abs_self (truncated A (2*n)-aim n A)) z₀
  have eq : (m:ℝ)*b = (first n A:ℝ)*a := by
    by_contra ne
    have t : (m:ℤ)*b ≠ (first n A:ℤ)*a := by exact_mod_cast ne
    have l : (1:ℝ) ≤ |(m:ℝ)*b-(first n A:ℝ)*a| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr t)
    apply l.not_gt
    rw [← e,abs_lt]
    constructor <;> linarith only [u,w,z,z₁,z₂,a₁,a₂]
  rw [← e,mul_left_comm] at eq
  exact mul_left_cancel₀ (by exact_mod_cast c.ne' : (first n A:ℝ) ≠ 0) eq

theorem hit_multiple (p : 0 < m) (q : m ≤ 2^n) (v : Hit n m A) :
    first n A ∣ m := by
  obtain ⟨a,h⟩ := v
  exact least_clears (m:=m) ⟨a,same_fraction p q h⟩

theorem sharp_error (p : 0 < m) (q : m ≤ 2^n) (v : Hit n m A) :
    (m:ℝ)*|truncated A (2*n)-aim n A| ≤ radius n/8 := by
  obtain ⟨a,h⟩ := v
  rwa [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) m),← abs_mul,mul_sub,same_fraction p q h]

end Interval251
#print axioms Interval251.radial
#print axioms Interval251.same_fraction
#print axioms Interval251.hit_multiple
#print axioms Interval251.sharp_error
