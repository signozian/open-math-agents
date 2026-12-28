import PriceRange

/-!
The odd sawtooth assigns value zero at integers. This convention
allows reciprocity across a discontinuity without an error term.
-/
noncomputable section
namespace Principal251
open Finset
open Classical

def saw (x : ℝ) := (Int.fract x - Int.fract (-x))/2

variable {x : ℝ}

theorem saw_neg (x : ℝ) : saw (-x) = -saw x := by
  rw [saw,saw,neg_neg,← neg_div,neg_sub]

theorem saw_zero : saw 0 = 0 := by simp [saw]

theorem saw_add (x : ℝ) (i : ℤ) : saw (x+i) = saw x := by
  rw [saw,saw,neg_add_rev,add_comm (-(i:ℝ)),← sub_eq_add_neg,Int.fract_sub_intCast,
    Int.fract_add_intCast]

theorem saw_sub (x : ℝ) (i : ℤ) : saw (x-i) = saw x := by
  rw [sub_eq_add_neg,← Int.cast_neg,saw_add]

theorem saw_positive (l : 0 < x) (h : x < 1) : saw x = x-1/2 := by
  have e := Int.fract_eq_self.mpr ⟨l.le,h⟩
  rw [saw,Int.fract_neg (by rw [e];exact l.ne'),e]
  ring

theorem saw_negative (l : -1 < x) (h : x < 0) : saw x = x+1/2 := by
  have e := saw_positive (neg_pos.mpr h) (by linarith only [l])
  rw [saw_neg] at e
  linarith only [e]

theorem saw_size (x : ℝ) : |saw x| ≤ 1/2 := by
  rw [saw,abs_le]
  constructor <;> linarith only [Int.fract_nonneg x,Int.fract_nonneg (-x),
    Int.fract_lt_one x,Int.fract_lt_one (-x)]

end Principal251
#print axioms Principal251.saw_neg
#print axioms Principal251.saw_zero
#print axioms Principal251.saw_add
#print axioms Principal251.saw_sub
#print axioms Principal251.saw_positive
#print axioms Principal251.saw_negative
#print axioms Principal251.saw_size
