import ShortEdges

/-!
Perturbing a product of two real differences and multiplying
by two exact word differences costs less than half an integer
at each sufficiently large scale.
-/
noncomputable section
namespace Projective251
open Finset Remote251 Erase251 Zero251 Limit251 Average251 Interval251
open Classical

variable {h x y X Y u v : ℝ}

theorem product_margin (l : 1 ≤ h) (a : |x| ≤ 36864*h) (b : |y| ≤ 36864*h)
    (p : h^4*|X-x| ≤ 256) (q : h^4*|Y-y| ≤ 256) :
    h^4*|X*Y-x*y| ≤ 20000000*h := by
  have t : 0 ≤ h := by linarith only [l]
  have c : |X| ≤ 37120*h := by
    have r : |X-x| ≤ 256 :=
      (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ l)).trans p
    linarith only [r,abs_sub_abs_le_abs_sub X x,a,l]
  have d := mul_le_mul p b (abs_nonneg _) (by norm_num)
  have e := mul_le_mul q c (abs_nonneg _) (by norm_num)
  rw [show X*Y-x*y=(X-x)*y+X*(Y-y) by ring]
  have z := mul_le_mul_of_nonneg_left (abs_add_le ((X-x)*y) (X*(Y-y)))
    (show 0 ≤ h^4 by positivity)
  rw [abs_mul,abs_mul] at z
  linarith only [z,d,e,t]

theorem half_integer (l : 1000000000000 ≤ h) (a : |u| ≤ 144*h) (b : |v| ≤ 144*h)
    (c : h^4*|x-y| ≤ 20000000*h) : |u*v*(x-y)| < 1/2 := by
  have t : 0 < h := by linarith only [l]
  have w := mul_le_mul a b (abs_nonneg _) (by positivity)
  have r := mul_le_mul c w (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
  have z := mul_le_mul_of_nonneg_right l (by positivity : 0 ≤ h^3)
  rw [abs_mul,abs_mul]
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ h^4)
  linarith only [r,z,show 0<h^3 by positivity]

theorem exact_product {a b c d u v w z : ℤ} {r s : ℝ}
    (p : |(u:ℝ)*v*(a*b-r)| < 1/2)
    (q : |(w:ℝ)*z*(c*d-s)| < 1/2)
    (e : (u:ℝ)*v*r = w*z*s) :
    u*v*(a*b) = w*z*(c*d) := by
  apply sub_eq_zero.mp
  apply Int.abs_lt_one_iff.mp
  have x : |(u:ℝ)*v*(a*b)-w*z*(c*d)| < 1 := by
    rw [abs_lt]
    constructor <;> linarith only [(abs_lt.mp p).1,(abs_lt.mp p).2,
      (abs_lt.mp q).1,(abs_lt.mp q).2,e]
  exact_mod_cast x

end Projective251
#print axioms Projective251.product_margin
#print axioms Projective251.half_integer
#print axioms Projective251.exact_product
