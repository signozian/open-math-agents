import SumDecay

/-!
Group masks by the binary length of their least denominator.
This replaces arbitrary counts of multipliers by a summable sum
over disjoint dyadic ranges.
-/
noncomputable section
namespace Average251
open Finset Remote251 Erase251 Zero251 Limit251
open Classical

def rankBits (n : ℕ) (A : Finset ℕ) := Nat.clog 2 (first n A)

def binSet (n k : ℕ) :=
  (range n).powerset.filter fun A => rankBits n A = k

def due (n k : ℕ) := ∑ A ∈ binSet n k, bill n A

variable {n k : ℕ} {A : Finset ℕ}

theorem bin_inside (n k : ℕ) : onList n (binSet n k) :=
  fun _ h => mem_powerset.mp (mem_filter.mp h).1

theorem bin_ceiling (n k : ℕ) : Ceiling n k (binSet n k) := by
  intro A a
  rw [← (mem_filter.mp a).2]
  exact Nat.le_pow_clog (by decide) (first n A)

theorem bin_lower (a : A ∈ binSet n k) : 2^k ≤ 2*first n A := by
  by_cases z : k=0
  · rw [z,pow_zero]
    have p := first_pos n A
    omega
  have b : ¬first n A ≤ 2^(k-1) := by
    intro h
    have v : rankBits n A ≤ k-1 := (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr h
    rw [(mem_filter.mp a).2] at v
    omega
  rw [show k = k-1+1 by omega,pow_succ,mul_comm]
  exact Nat.mul_le_mul_left _ (le_of_not_ge b)

theorem cost_by_band (h : 32 ≤ n) (k : ℕ) :
    2^k * due n k ≤ 2 * (∑ A ∈ binSet n k, weight (refSum n) A) := by
  rw [due,mul_sum,mul_sum]
  apply sum_le_sum
  intro A a
  have p := first_pos n A
  have b : (2:ℝ)^k ≤ 2*first n A := by exact_mod_cast bin_lower a
  rw [bill,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right b (weights_ok h (bin_inside n k) a)]

theorem due_small (g : Measured) (h : 2^32 ≤ n) (l : k ≤ 14592) :
    due n k ≤ 8/(2:ℝ)^7235 := by
  have t := (cost_by_band (by omega : 32 ≤ n) k).trans
    (mul_le_mul_of_nonneg_left (low_range g h l (bin_inside n k) (bin_ceiling n k))
      (by norm_num))
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^k)
  apply t.trans
  rw [rate]
  rw [← mul_assoc,show (2:ℝ)*4=8 by norm_num,← mul_div_assoc,← mul_div_assoc,mul_comm (8:ℝ)]

theorem due_middle (h : 2^32 ≤ n) (a : 14592 ≤ k) (l : k ≤ 45056) :
    due n k ≤ decay (2/3) k := by
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^k)
  apply (cost_by_band (by omega : 32 ≤ n) k).trans
  exact (mul_le_mul_of_nonneg_left
    (middle_range h (by omega) l (bin_inside n k) (bin_ceiling n k))
    (by norm_num)).trans (middle_compare k)

theorem due_large (h : 32 ≤ n) (a : 45056 ≤ k) :
    due n k ≤ decay (8/9) k := by
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^k)
  exact (cost_by_band h k).trans ((mul_le_mul_of_nonneg_left
    (upper_range h (by omega) (bin_inside n k) (bin_ceiling n k))
    (by norm_num)).trans (upper_compare k))

end Average251
#print axioms Average251.bin_lower
#print axioms Average251.cost_by_band
#print axioms Average251.due_small
#print axioms Average251.due_middle
#print axioms Average251.due_large
