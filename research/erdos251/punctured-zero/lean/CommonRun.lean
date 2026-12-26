import CollapseOrder

/-!
Two exact trajectories through the same consecutive labels agree
at the entrance once the end discrepancy is small enough. A common
endpoint then detects the change in length by a congruence.
-/
noncomputable section
namespace Info251

theorem common_run {d q k : ℕ} {x y X Y : ℝ} {A B c : ℤ} (hd : 0 < d)
    (hq : 0 < q) (a : (d:ℝ)*x = A) (b : (q:ℝ)*y = B)
    (p : (2:ℝ)^k*x-c = X) (r : (2:ℝ)^k*y-c = Y)
    (close : d*q*|X-Y| < (2:ℝ)^k) : x = y := by
  have e : (2:ℝ)^k*((d:ℝ)*q*(x-y)) = d*q*(X-Y) := by
    rw [← p,← r]
    ring
  have l : |(d:ℝ)*q*(x-y)| < 1 := by
    apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ 2^k)
    rw [mul_one,← abs_of_pos (by positivity : (0:ℝ) < 2^k),← abs_mul,e,
      abs_mul ((d:ℝ)*q),abs_of_nonneg (by positivity : (0:ℝ) ≤ d*q),
      abs_of_pos (by positivity : (0:ℝ)<2^k)]
    exact close
  have eq : (d:ℝ)*q*(x-y) = (((q:ℤ)*A - d*B:ℤ):ℝ) := by
    push_cast
    rw [← a,← b]
    ring
  rw [eq] at l
  have z : |(q:ℤ)*A-d*B| < 1 := by exact_mod_cast l
  have t := abs_lt.mp z
  rw [show (q:ℤ)*A-d*B = 0 by omega,Int.cast_zero] at eq
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (by positivity))

theorem length_congruence {x y : ℝ} {d k h : ℕ} {A B : ℤ} (red : Reduced d x)
    (cop : IsCoprime (d:ℤ) 2)
    (old : 2^(k+h)*x - A = y)
    (new : 2^k*x - B = y) :
    (d:ℤ) ∣ 2^h-1 := by
  apply (IsCoprime.pow_right (n:=k) cop).dvd_of_dvd_mul_left
  rw [← red.dvd_criterion]
  refine ⟨A-B,?_⟩
  push_cast
  rw [pow_add] at old
  linarith only [old,new]

end Info251
#print axioms Info251.common_run
#print axioms Info251.length_congruence
