import WordPhase

/-!
A polynomial bound on the genuine tail already suffices at a
logarithmic width. All finite constants are explicit.
-/
noncomputable section
namespace Collision251
open Remote251 Zero251

def width (n : ℕ) := 4*(n.log2+1)

theorem width_lower (n : ℕ) : n^4 ≤ 2^(width n) := by
  rw [width,mul_comm,pow_mul]
  exact Nat.pow_le_pow_left (Nat.lt_log2_self (n:=n)).le _

theorem width_upper {n : ℕ} (h : 0 < n) : width n ≤ 4*n := by
  have u := (Nat.log2_lt h.ne').mpr (Nat.lt_two_pow_self (n:=n))
  unfold width
  omega

theorem local_tail {n i : ℕ} (big : 20000 ≤ n) (h : i ≤ n) :
    4*(n:ℝ)*T (i+width n) ≤ 2^(width n) := by
  have p := width_upper (by omega : 0 < n)
  have q : ((i+width n:ℕ):ℝ)+2 ≤ 7*(n:ℝ) := by
    exact_mod_cast (show i+width n+2 ≤ 7*n by omega)
  have g := pow_le_pow_left₀ (by positivity) q 2
  have a := (tail_height (i+width n)).2.trans
    (mul_le_mul_of_nonneg_left g (by norm_num))
  have v := mul_le_mul_of_nonneg_left a (by positivity : (0:ℝ) ≤ 4*n)
  have u : (n:ℝ)^4 ≤ 2^(width n) := by exact_mod_cast width_lower n
  have b : (19600:ℝ) ≤ n := by exact_mod_cast (show 19600 ≤ n by omega)
  linarith only [v,u,mul_le_mul_of_nonneg_right b (by positivity : (0:ℝ) ≤ (n:ℝ)^3)]

theorem difference_bound {n i j : ℕ} (big : 20000 ≤ n) (h : i ≤ n) (g : j ≤ n) :
    |4*(n:ℝ)*(T (i+width n)-T (j+width n))| ≤ 2^(width n) := by
  have low (t : ℕ) := mul_nonneg (by positivity : (0:ℝ) ≤ 4*n) (tail_height t).1
  rw [abs_le,mul_sub]
  constructor <;> linarith only [local_tail big h,local_tail big g,
    low (i+width n),low (j+width n)]

end Collision251
#print axioms Collision251.width_lower
#print axioms Collision251.width_upper
#print axioms Collision251.local_tail
#print axioms Collision251.difference_bound
