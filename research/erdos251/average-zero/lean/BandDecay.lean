import ThreeRanges

/-!
An explicit summable bound for the two larger ranges. Group powers
in small bundles to avoid evaluating large rational expressions.
-/
noncomputable section
namespace Average251
open Finset Remote251 Erase251 Zero251 Limit251
open Classical

def decay (r : ℝ) (k : ℕ) := 2^32*((k:ℝ)+1)^4*r^k

variable {r : ℝ} {k i d j : ℕ}

theorem decay_pos (p : 0 ≤ r) (k : ℕ) : 0 ≤ decay r k := by
  unfold decay
  positivity

theorem decay_step (p : 0 ≤ r) (q : r ≤ 8/9) (h : 100 ≤ k) :
    decay r (k+1) ≤ decay r k * (15/16) := by
  have a : (100:ℝ) ≤ k := by exact_mod_cast h
  have w := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ k+1+1)
    (show (k:ℝ)+1+1 ≤ (101/100)*(k+1) by linarith only [a]) 4
  rw [mul_pow] at w
  have v := mul_le_mul w q p (by positivity)
  have u : ((k:ℝ)+1+1)^4*r ≤ (k+1)^4*(15/16) := by
    linarith only [v,show (0:ℝ) ≤ ((k:ℝ)+1)^4 by positivity]
  unfold decay
  rw [Nat.cast_add,Nat.cast_one,pow_succ r]
  linarith only [mul_le_mul_of_nonneg_left u (by positivity : (0:ℝ) ≤ 2^32*r^k)]

theorem decay_seed (p : 0 ≤ r) (q : r ≤ 1) (h : k+1 ≤ 2^16)
    (v : d*i ≤ k) (f : r^d*2^j ≤ 1) (w : 7496 ≤ j*i) :
    decay r k ≤ 1/(2:ℝ)^7400 := by
  have u : r^(d*i)*2^(j*i) ≤ 1 := by
    rw [pow_mul,pow_mul,← mul_pow]
    exact pow_le_one₀ (by positivity) f
  have a : (2:ℝ)^32*((k:ℝ)+1)^4 ≤ 2^96 := by
    have z : (k:ℝ)+1 ≤ 2^16 := by exact_mod_cast h
    apply le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) z 4) (by positivity))
    norm_num
  have b := mul_le_mul a (pow_le_pow_of_le_one p q v) (by positivity) (by positivity)
  rw [decay,le_div_iff₀ (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_right b (by positivity))
  rw [mul_comm ((2:ℝ)^96), mul_assoc,← pow_add]
  exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) w)
    (by positivity)) u

theorem middle_seed : decay (2/3) 14592 ≤ 1/(2:ℝ)^7400 :=
  decay_seed (d:=12) (i:=1216) (j:=7) (by norm_num) (by norm_num) (by decide)
    (by decide) (by norm_num) (by decide)

theorem upper_seed : decay (8/9) 45056 ≤ 1/(2:ℝ)^7400 :=
  decay_seed (d:=6) (i:=7509) (j:=1) (by norm_num) (by norm_num) (by decide)
    (by decide) (by norm_num) (by decide)

end Average251
#print axioms Average251.decay_step
#print axioms Average251.decay_seed
#print axioms Average251.middle_seed
#print axioms Average251.upper_seed
