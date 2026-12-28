import ArithmeticInput

/-!
A critical arc has radius equal to a strictly positive error of a
reduced fraction. The product of the radius and its denominator is
less than one half. The signed numerator may be negative.
-/
noncomputable section
namespace Return251
open Finset Principal251
open Classical

structure Critical (x r : ℝ) (p : ℤ) (q : ℕ) : Prop where
  pos : 0 < q
  active : 0 < r
  narrow : 2*(q:ℝ)*r < 1
  residual : (q:ℝ)*x-p=r
  primitive : ∃ a c : ℤ, (q:ℤ)*c-p*a=1

def line (p : ℤ) (q : ℕ) (m z : ℤ) := (q:ℤ)*z-p*m
def level (r : ℝ) (m : ℤ) : ℤ := ⌊2*(m:ℝ)*r⌋
def between (x r : ℝ) (m z : ℤ) := -r ≤ (m:ℝ)*x-z ∧ (m:ℝ)*x-z < r
def touched (x r : ℝ) (m : ℤ) := ∃ z : ℤ, between x r m z

variable {x r : ℝ} {p m z : ℤ} {q : ℕ}

theorem Critical.small (g : Critical x r p q) : r < 1/2 := by
  have p : (1:ℝ) ≤ q := by exact_mod_cast g.pos
  linarith only [g.narrow,mul_le_mul_of_nonneg_right p g.active.le]

theorem Critical.shear (g : Critical x r p q) (m z : ℤ) :
    (m:ℝ)*r = line p q m z + (q:ℝ)*(m*x-z) := by
  rw [← g.residual,line]
  push_cast
  ring

theorem Critical.level_eq (g : Critical x r p q) (y : between x r m z) :
    level r m = 2*line p q m z + (if (m:ℝ)*x-z<0 then -1 else 0) := by
  have f := g.shear m z
  have d : (0:ℝ) < q := Nat.cast_pos.mpr g.pos
  have c := mul_le_mul_of_nonneg_left y.1 d.le
  have k := mul_lt_mul_of_pos_left y.2 d
  split_ifs with h
  · rw [level,Int.floor_eq_iff]
    push_cast
    have s := mul_neg_of_pos_of_neg d h
    constructor <;> linarith only [f,c,s,g.narrow]
  rw [level,Int.floor_eq_iff]
  push_cast
  have s := mul_nonneg d.le (not_lt.mp h)
  constructor <;> linarith only [f,k,s,g.narrow]

end Return251
#print axioms Return251.Critical.small
#print axioms Return251.Critical.shear
#print axioms Return251.Critical.level_eq
