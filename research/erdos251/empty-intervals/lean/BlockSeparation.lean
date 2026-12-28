import Saturation

/-!
The numerical survey has a purely integral interface. The checker
for a single row excludes every translated rational with a small
residual and allows the full dyadic factor up to the starting rank.
-/
noncomputable section
namespace Interval251
open Finset Remote251 Erase251 Zero251 Limit251 Average251
open Classical

def verifiedBlock (i m k : ℕ) : Prop :=
  guardWord (originalBlock i m) (2^m) (2^88) (2^k)

variable {i m k b v : ℕ} {y : ℝ}

theorem cheap_height (h : i ≤ 2^34) : T i + 1 ≤ (2:ℝ)^88 := by
  have r : (i:ℝ) ≤ 2^34 := by exact_mod_cast h
  have w := (tail_height i).2.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (add_le_add_left r 2) 2) (by norm_num))
  linarith only [w]

theorem descend_grid (c : clears (2^v*b) y) (l : v ≤ i) :
    clears b ((2:ℝ)^i*y-pre i) := by
  obtain ⟨z,e⟩ := c.scale (mul_dvd_mul_right (pow_dvd_pow 2 l) b)
  refine ⟨z-b*(pre i:ℤ),?_⟩
  push_cast at e ⊢
  rw [mul_sub,← mul_assoc,mul_comm (b:ℝ) (2^i),e]

theorem block_avoids (g : verifiedBlock i m k) (h : i+m ≤ 2^34)
    (s : 0 < b) (a : b ≤ 2^k) (l : v ≤ i) (c : clears (2^v*b) y) :
    1 < (2:ℝ)^(i+m)*|classicalTotal-y| := by
  by_contra! no
  apply a.not_gt (guard_excludes s (descend_grid c l) g _)
  push_cast
  have d := block_tail i m
  rw [show T i = (2:ℝ)^i*classicalTotal-pre i by rw [T,← classicalTotal_eq]] at d
  have j := cheap_height h
  have f := (tail_height (i+m)).1
  rw [pow_add] at no
  have x := mul_le_mul_of_nonneg_left (le_abs_self (classicalTotal-y))
    (show (0:ℝ) ≤ 2^i*2^m by positivity)
  have z := mul_le_mul_of_nonneg_left (neg_le_abs (classicalTotal-y))
    (show (0:ℝ) ≤ 2^i*2^m by positivity)
  rw [abs_le]
  constructor <;> linarith only [d,j,f,x,z,no]

theorem block_clearance (g : verifiedBlock i m k) (h : i+m ≤ 2^34)
    (s : 0 < b) (a : b ≤ 2^k) (l : v ≤ i) (z : ℤ) :
    1 < (2:ℝ)^(i+m)*|((2^v*b:ℕ):ℝ)*classicalTotal-z| := by
  let d := 2^v*b
  have p : 0 < d := Nat.mul_pos (by positivity) s
  let x := (z:ℝ)/d
  have e : (d:ℝ)*x = z := mul_div_cancel₀ _ (by positivity)
  have w := block_avoids g h s a l (y:=x) ⟨z,e⟩
  change 1 < (2:ℝ)^(i+m)*|(d:ℝ)*classicalTotal-z|
  rw [← e,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact w.trans_le (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast p)) (by positivity))

end Interval251
#print axioms Interval251.cheap_height
#print axioms Interval251.descend_grid
#print axioms Interval251.block_avoids
#print axioms Interval251.block_clearance
