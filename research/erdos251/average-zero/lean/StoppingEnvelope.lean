import GeneratingBounds

/-!
A common envelope for the costs of every possible stopping row.
After three times the number of keeps it decays geometrically.
-/
noncomputable section
namespace Average251
open Finset Remote251 Erase251 Zero251 Limit251
open Classical

def sizeFactor (i : ℕ) : ℝ := 1+400*((i:ℝ)+2)^2

def roof (t : ℕ) : ℝ := 2^20 * (t:ℝ)^2 * (4/3)^t

def rowCap (i t : ℕ) : ℝ := roof t * (7/8)^(i-3*t)

variable {i n t : ℕ}

theorem size_pos (i : ℕ) : 0 ≤ sizeFactor i := by unfold sizeFactor; positivity
theorem roof_pos (t : ℕ) : 0 ≤ roof t := by unfold roof; positivity
theorem row_pos (i t : ℕ) : 0 ≤ rowCap i t :=
  mul_nonneg (roof_pos t) (by positivity)

theorem early_size (h : 8 ≤ t) (l : i ≤ 3*t) :
    32*sizeFactor i ≤ 2^20 * (t:ℝ)^2 := by
  have a : (8:ℝ) ≤ t := by exact_mod_cast h
  have b : (i:ℝ) ≤ 3*t := by exact_mod_cast l
  have c := pow_le_pow_left₀ (by positivity : 0 ≤ (i:ℝ)+2)
    (show (i:ℝ)+2 ≤ 4*t by linarith only [a,b]) 2
  unfold sizeFactor
  nlinarith only [c,a]

theorem late_size (h : 8 ≤ t) (l : 3*t ≤ i) :
    (2:ℝ)^t * (32*(3/4)^i) * sizeFactor i ≤ rowCap i t := by
  induction i, l using Nat.le_induction with
  | base =>
    have p := early_size h (le_refl (3*t))
    have u : (2:ℝ)^t*(3/4)^(3*t) ≤ (4/3)^t := by
      rw [pow_mul,← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) _
    have v := mul_le_mul p u (by positivity) (by positivity)
    rw [rowCap,Nat.sub_self,pow_zero,mul_one,roof]
    linarith only [v]
  | succ i hi ih =>
    have l : (24:ℝ) ≤ i := by exact_mod_cast (show 24 ≤ i by omega)
    have a : (3/4)*sizeFactor (i+1) ≤ (7/8)*sizeFactor i := by
      unfold sizeFactor
      push_cast
      nlinarith only [l,mul_le_mul_of_nonneg_right l (Nat.cast_nonneg (α:=ℝ) i)]
    have p := mul_le_mul_of_nonneg_left a
      (by positivity : 0 ≤ (2:ℝ)^t * (32*(3/4)^i))
    have b : rowCap (i+1) t = rowCap i t * (7/8) := by
      unfold rowCap
      rw [show i+1-3*t = (i-3*t)+1 by omega,pow_succ,mul_assoc]
    rw [b,pow_succ]
    linarith only [p,mul_le_mul_of_nonneg_right ih (by norm_num : (0:ℝ) ≤ 7/8)]

theorem roof_sum (t n : ℕ) :
    (∑ i ∈ range n, rowCap i t) ≤ (3*(t:ℝ)+8)*roof t := by
  apply le_trans (sum_le_sum_of_subset_of_nonneg
    (range_mono (show n ≤ 3*t+n by omega)) (fun i _ _ => row_pos i t))
  rw [sum_range_add]
  have a : (∑ i ∈ range (3*t), rowCap i t) = 3*(t:ℝ)*roof t := by
    have eq (i : ℕ) (hi : i ∈ range (3*t)) : rowCap i t = roof t := by
      rw [rowCap,Nat.sub_eq_zero_of_le (mem_range.mp hi).le,pow_zero,mul_one]
    rw [sum_congr rfl eq,sum_const,nsmul_eq_mul,card_range]
    push_cast
    rfl
  have b : (∑ j ∈ range n, rowCap (3*t+j) t) ≤ 8*roof t := by
    simp only [rowCap,Nat.add_sub_cancel_left]
    rw [← mul_sum,mul_comm]
    have w : (∑ j ∈ range n, (7/8:ℝ)^j) ≤ 8 := by
      linarith only [geom_sum_mul (7/8:ℝ) n, show (0:ℝ) ≤ (7/8:ℝ)^n by positivity]
    exact mul_le_mul_of_nonneg_right w (roof_pos t)
  rw [a]
  linarith only [b]

end Average251
#print axioms Average251.early_size
#print axioms Average251.late_size
#print axioms Average251.roof_sum
