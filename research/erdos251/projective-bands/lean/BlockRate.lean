import BlockList

/-!
The convergent-block certificate is integral. Its list and
length are independent of the center of the test. This gives
the same relative bound as the column verification.
-/
noncomputable section
namespace Projective251
open Finset Remote251 Erase251 Zero251 Limit251 Average251 Interval251
open Classical

def certified (n : ℕ) (z : ℚ) : Prop :=
  z.den*(2*z.den*(bits n:ℤ)-(2:ℤ)^(2*n)*z.num).natAbs ≤ 2^(2*n)

def Decomposition (n : ℕ) : Prop :=
  ∃ s : List ℚ, extent s = halfLength n ∧
    (∀ z ∈ s, certified n z) ∧ 2^26*16*s.length < (sizeAt n)^4

variable {n : ℕ} {z : ℚ}

theorem certified.slope (v : certified n z) :
    (z.den:ℝ)^2*|2*refSum n-(z:ℝ)| ≤ 1 := by
  have a : (z.den:ℝ)*↑(2*z.den*(bits n:ℤ)-(2:ℤ)^(2*n)*z.num).natAbs ≤ (2:ℝ)^(2*n) :=
    by exact_mod_cast (show z.den*(2*z.den*(bits n:ℤ)-(2:ℤ)^(2*n)*z.num).natAbs ≤ 2^(2*n) from v)
  rw [Nat.cast_natAbs,Int.cast_abs] at a
  push_cast at a
  have e : (z.den:ℝ)*(z:ℝ) = z.num := by exact_mod_cast z.den_mul_eq_num
  rw [← unroll,← e,show (2:ℝ)*z.den*(2^(2*n)*refSum n)-2^(2*n)*(z.den*(z:ℝ)) =
    2^(2*n)*(z.den:ℝ)*(2*refSum n-z) by ring,abs_mul,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^(2*n)*z.den)] at a
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<2^(2*n) by positivity)
  linarith only [a]

theorem product_expectation (h : 0 < n) :
    8*(2*(halfLength n:ℝ)*(radius n/8)) = height n^4 := by
  rw [halfLength_eq h,lengthAt,height]
  push_cast
  linarith only [congrArg (fun x : ℝ => (sizeAt n:ℝ)^4*x) (radial n)]

theorem Decomposition.rate (h : 0 < n) (d : Decomposition n) (L : ℤ) (y : ℝ) :
    (2:ℝ)^26 * |8*(samples n L y:ℝ)-height n^4| < height n^4 := by
  obtain ⟨s,v,p,u⟩ := d
  have z := radius_pos n
  have w : radius n/8 ≤ 1/2 := by
    have g := radius_anti (Nat.zero_le n)
    norm_num [radius] at g ⊢
    linarith only [g,z]
  have b := block_list s (2*refSum n) (radius n/8) (by positivity) w
    (fun i a => certified.slope (p i a)) L y
  rw [v] at b
  change |(samples n L y:ℝ)-2*halfLength n*(radius n/8)| ≤ 2*s.length at b
  have c : (2:ℝ)^26*16*s.length < height n^4 := by
    unfold height
    exact_mod_cast u
  rw [← product_expectation h,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<8)]
  linarith only [b,c,product_expectation h]

end Projective251
#print axioms Projective251.certified.slope
#print axioms Projective251.product_expectation
#print axioms Projective251.Decomposition.rate
