import CoverCharge

/-!
The finite potential has at least half a unit of terminal height.
Only the elementary quadratic envelope for the primes is used.
-/
noncomputable section
namespace Average251
open Finset Remote251 Erase251 Zero251 Limit251
open Classical

variable {n i : ℕ}

theorem cap_ceiling (h : 32 ≤ n) : 4*cap n ≤ 2^n := by
  induction n, h using Nat.le_induction with
  | base => norm_num [cap]
  | succ k hk ih =>
    rw [pow_succ]
    unfold cap at *
    nlinarith only [ih,hk,Nat.mul_le_mul hk (le_refl k)]

theorem finite_half (h : 32 ≤ n) : 1/2 ≤ base (refSum n) n := by
  have u := (stop_cap ∅ n).2
  rw [bare_value,bare_length,show radius (2*n) = radius n*radius n by rw [← radius_sum,two_mul]] at u
  have p : (cap n:ℝ)*radius n ≤ 1/4 := by
    have r : (4:ℝ)*cap n ≤ 2^n := by exact_mod_cast cap_ceiling h
    rw [radius,mul_one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [r]
  have a : G n - base (refSum n) n ≤ 1/4 := by
    rw [against,mul_comm,← le_div_iff₀ (by positivity : (0:ℝ)<2^n)]
    apply u.trans
    rw [← mul_assoc]
    have t := mul_le_mul_of_nonneg_right p (radius_pos n).le
    simpa only [radius,mul_one_div] using t
  have lo := G_nonneg (n+1+1)
  rw [G_succ,G_succ] at lo
  have b : (1:ℝ) ≤ g n := by exact_mod_cast g_pos n
  have c : (1:ℝ) ≤ g (n+1) := by exact_mod_cast g_pos (n+1)
  linarith only [lo,b,c,a]

theorem prefix_half (h : 32 ≤ n) (l : i ≤ n) : 1/2 ≤ base (refSum n) i := by
  induction l using Nat.decreasingInduction with
  | self => exact finite_half h
  | of_succ j _ ih =>
    rw [base_step] at ih
    have b : (1:ℝ) ≤ g j := by exact_mod_cast g_pos j
    linarith only [ih,b]

theorem prefix_pos (h : 32 ≤ n) (l : i ≤ n) : 0 < base (refSum n) i :=
  lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (prefix_half h l)

theorem prefix_high (n i : ℕ) :
    base (refSum n) i ≤ 100*((i:ℝ)+2)^2 :=
  (base_le n i).trans ((G_le_poly i).trans (by
    nlinarith [Nat.cast_nonneg (α:=ℝ) i]))

end Average251
#print axioms Average251.cap_ceiling
#print axioms Average251.finite_half
#print axioms Average251.prefix_half
#print axioms Average251.prefix_high
