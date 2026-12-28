import SupremumValue

/-!
Two integer cross products and an interval for the open rate
certify the floor of a scaled jump factor. No assumption on
whether the supremum is attained is required.
-/
noncomputable section
namespace Return251
open Finset Principal251
open Classical

variable {x r : ℝ} {q l u Q R n : ℕ}

theorem factor_floor (p : 0 < q) (y : 0 < Q)
    (a : 2*(l:ℝ) < Q*bestOpen x r) (b : (Q:ℝ)*bestOpen x r ≤ 2*u)
    (f : n*2*q*u ≤ Q*R) (g : Q*R ≤ (n+1)*2*q*l) :
    ⌊(R:ℝ)*factor x r q⌋₊ = n := by
  have v : (0:ℝ) < Q := Nat.cast_pos.mpr y
  have w : (0:ℝ) < q := Nat.cast_pos.mpr p
  have h : 0 < bestOpen x r := pos_of_mul_pos_right
    (lt_of_le_of_lt (by positivity) a) v.le
  have z : 0 < (q:ℝ)*bestOpen x r := mul_pos w h
  have s : (n:ℝ)*2*q*u ≤ (Q:ℝ)*R := by exact_mod_cast f
  have t : (Q:ℝ)*R ≤ ((n:ℝ)+1)*2*q*l := by exact_mod_cast g
  rw [factor,mul_one_div,Nat.floor_eq_iff (by positivity),le_div_iff₀ z,div_lt_iff₀ z]
  constructor
  · apply le_of_mul_le_mul_left _ v
    linarith only [s,mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (n:ℝ)*q)]
  apply lt_of_mul_lt_mul_left _ v.le
  linarith only [t,mul_lt_mul_of_pos_left a (by positivity : 0 < ((n:ℝ)+1)*q)]

end Return251
#print axioms Return251.factor_floor
