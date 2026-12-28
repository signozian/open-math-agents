import ProjectiveExit

/-!
An explicit polynomial bound on the true-prime band length
after removing its dyadic factor. This also controls the terminal
correction against any fixed denominator.
-/
noncomputable section
namespace Projective251
open Finset Remote251 Erase251 Zero251 Limit251 Average251 Interval251
open Classical

open Filter

variable {n d m : ℕ}

theorem size_bound (p : 0 < n) : sizeAt n ≤ 1700*n^2 := by
  have a : (sizeAt n:ℝ) ≤ 17*((↑(2*n+6:ℕ):ℝ)+2)^2 := Prior.nth_prime_le _
  have b : (↑(2*n+6:ℕ):ℝ)+2 ≤ 10*n :=
    by exact_mod_cast (show 2*n+6+2 ≤ 10*n by omega)
  have c := a.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by positivity) b 2) (by norm_num))
  have h : (sizeAt n:ℝ) ≤ 1700*n^2 := by linarith only [c]
  exact_mod_cast h

theorem cap_bound (p : 0 < n) : cap n ≤ 1600*n^2 := by
  unfold cap
  have b := Nat.pow_le_pow_left (show 2*n+2 ≤ 4*n by omega) 2
  nlinarith only [b]

theorem band_budget (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, 16*d*(sizeAt n)^4*cap n ≤ 2^n := by
  let C := 16*d*1700^4*1600
  have h := tendsto_pow_const_div_const_pow_of_one_lt 10 (by norm_num : (1:ℝ)<2)
  have lim : Tendsto (fun n : ℕ => (C:ℝ)*((n:ℝ)^10/2^n)) atTop (nhds 0) := by
    simpa only [mul_zero] using h.const_mul (C:ℝ)
  filter_upwards [lim.eventually_lt_const (by norm_num : (0:ℝ)<1),eventually_ge_atTop 1]
    with n b p
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at b
  have f : C*n^10 ≤ 2^n := by exact_mod_cast b.le
  apply le_trans _ f
  calc
    _ ≤ 16*d*(1700*n^2)^4*(1600*n^2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (size_bound p) _)) (cap_bound p)
    _ = _ := by unfold C;ring

theorem inner_shift (l : lengthAt n ≤ m) :
    radius n/8 < (m:ℝ)*(classicalTotal-refSum n) := by
  have w : (2:ℝ)^n ≤ m := by exact_mod_cast (basic_price n).trans l
  have z := mul_le_mul_of_nonneg_right w (sub_nonneg.mpr (ref_limits n).2)
  have a := mul_le_mul_of_nonneg_left z (show (0:ℝ) ≤ 2^n by positivity)
  have e := original_length n
  rw [show (2:ℝ)^(2*n)=2^n*2^n by rw [← pow_add,two_mul]] at e
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ 2^n by positivity)
  linarith only [radial n,a,e,tail_two (2*n)]

theorem outer_shift (u : m < 2*lengthAt n) (b : 16*d*(sizeAt n)^4*cap n ≤ 2^n) :
    (d:ℝ)*m*(classicalTotal-refSum n) ≤ 1/8 := by
  have v : (m:ℝ) ≤ 2*(2:ℝ)^n*(sizeAt n:ℝ)^4 := by
    rw [mul_assoc]
    exact_mod_cast u.le
  have a := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α:=ℝ) d))
    (sub_nonneg.mpr (ref_limits n).2)
  have w : (16:ℝ)*d*(sizeAt n:ℝ)^4*cap n ≤ 2^n := by exact_mod_cast b
  have y := (mul_le_mul_of_nonneg_left (cap_upper n)
    (show (0:ℝ) ≤ 16*d*(sizeAt n:ℝ)^4 by positivity)).trans w
  rw [← original_length n,show (2:ℝ)^(2*n)=2^n*2^n by rw [← pow_add,two_mul]] at y
  apply le_trans a
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<2^n by positivity)
  linarith only [y]

end Projective251
#print axioms Projective251.size_bound
#print axioms Projective251.cap_bound
#print axioms Projective251.band_budget
#print axioms Projective251.inner_shift
#print axioms Projective251.outer_shift
