import FixedWidth
import LabelGrowth

/-!
A constant-factor bound for changing a prime index by a factor
of at most four. Both directions follow from elementary Chebyshev
estimates in the pinned library.
-/
noncomputable section
namespace Interval251
open Finset Remote251 Erase251 Zero251 Limit251 Average251
open Classical

open Real

theorem index_bound (j : ℕ) : ((j:ℝ)+2)*Real.log ((j:ℝ)+2) ≤ 16*p j := by
  have v : (j:ℝ)+2 ≤ p j := by exact_mod_cast Nat.add_two_le_nth_prime j
  have l : 1 < (p j:ℝ) := by linarith only [v,Nat.cast_nonneg (α:=ℝ) j]
  have w := Chebyshev.pi_le_log4_mul_div l
  rw [Nat.floor_natCast,show (p j).primeCounting = j+1 from Prior.pi_nth _,
    Nat.cast_add,Nat.cast_one,Real.log_sqrt (by positivity)] at w
  have c := (le_div_iff₀ (half_pos (Real.log_pos l))).mp (sub_le_iff_le_add.mpr w)
  have f := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos
    (Real.sqrt_pos_of_pos (show (0:ℝ)<p j by positivity))) (Real.sqrt_nonneg (p j:ℝ))
  rw [Real.log_sqrt (by positivity)] at f
  have a := mul_le_mul_of_nonneg_right
    (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)) (Nat.cast_nonneg (α:=ℝ) (p j))
  have b := mul_le_mul_of_nonneg_left
    (Real.log_le_log (by positivity) v) (by positivity : (0:ℝ) ≤ j+2)
  linarith only [c,f,a,b,Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) (p j)),
    Real.sqrt_nonneg (p j:ℝ),mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (Real.log_pos l).le]

theorem fourfold {i j : ℕ} (h : i ≤ 4*j) : (p i:ℝ) ≤ 2688*p j := by
  have b : (i:ℝ)+2 ≤ 4*((j:ℝ)+2) := by exact_mod_cast (show i+2 ≤ 4*(j+2) by omega)
  have z : Real.log ((i:ℝ)+2) ≤ 3*Real.log ((j:ℝ)+2) := by
    apply (Real.log_le_log (by positivity) b).trans
    rw [Real.log_mul (by norm_num) (by positivity),show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    push_cast
    linarith only [Real.log_le_log (by norm_num : (0:ℝ)<2)
      (show (2:ℝ) ≤ j+2 by linarith only [Nat.cast_nonneg (α:=ℝ) j])]
  have k := mul_le_mul b z
    (Real.log_nonneg (by linarith only [Nat.cast_nonneg (α:=ℝ) i])) (by positivity)
  linarith only [Thin251.prime_log i,k,index_bound j]

end Interval251
#print axioms Interval251.index_bound
#print axioms Interval251.fourfold
