import JumpSign
import SameSlope

/-!
A proposed sequence of uniformly small visits. The error budget
uses the height five steps ahead, which will cover any two
successive changes of the approximating fraction.
-/
noncomputable section
namespace Parity251
open Finset
open Classical

structure Trace where
  H : ℕ → ℤ
  mono : Monotone H
  large : ∀ k : ℤ, ∃ n, k ≤ H n
  y : ℕ → ℝ
  step : ∀ n, y (n+1)=2*y n
  point : ℕ → Point
  cap : ∀ n, (point n).q ≤ H n
  budget : ∀ n, 49*(H (n+5):ℝ)*(point n).err (y n)<22
  away : ∀ n, (point n).signed (y n) ≠ 0

namespace Trace

def D (T : Trace) (n : ℕ) : ℝ := (T.point n).err (T.y n)
def E (T : Trace) (n : ℕ) : ℝ := (T.point n).signed (T.y n)
def Q (T : Trace) (n : ℕ) : ℤ := (T.point n).q
def A (T : Trace) (n : ℕ) : ℤ := (T.point n).a
def jump (T : Trace) (n : ℕ) : Prop := (T.point n).det (T.point (n+1)) ≠ 0

variable (T : Trace) (n : ℕ)

theorem dpos : 0 < T.D n := abs_pos.mpr (T.away n)

theorem qpos : 0 < T.Q n := (T.point n).pos

theorem hpos : 0 < T.H n := (T.qpos n).trans_le (T.cap n)

theorem cost {m i : ℕ} (a : i ≤ m+5) :
    49*(T.H i:ℝ)*T.D m < 22 :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Int.cast_le.mpr (T.mono a)) (by norm_num : (0:ℝ) ≤ 49))
      (T.dpos m).le) (T.budget m)

theorem ratio {m i : ℕ} (a : i ≤ m+5) :
    49*(T.Q i:ℝ)*T.D m < 22 := by
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Int.cast_le.mpr (T.cap i)) (by norm_num : (0:ℝ) ≤ 49))
      (T.dpos m).le) (T.cost a)

theorem sign (h : T.jump n) :
    Oriented (T.point n) (T.point (n+1)) (T.y n) (T.y (n+1)) := by
  apply oriented_of_bounds h (T.step n)
  · change 2*(T.Q (n+1):ℝ)*T.D n < 1
    linarith only [T.ratio (show n+1 ≤ n+5 by omega)]
  · change (T.Q n:ℝ)*T.D (n+1) < 1
    linarith only [T.ratio (show n ≤ (n+1)+5 by omega)]

theorem balance (h : T.jump n) :
    2*(T.Q (n+1):ℝ)*T.D n+T.Q n*T.D (n+1)=1 :=
  (T.sign n h).balance (T.step n)

theorem flat (h : ¬T.jump n) :
    (T.Q n=T.Q (n+1) ∧ T.A (n+1)=2*T.A n ∧ T.E (n+1)=2*T.E n) ∨
    (T.Q n=2*T.Q (n+1) ∧ T.A (n+1)=T.A n ∧ T.E (n+1)=T.E n) := by
  have z := Point.follow_errors (not_not.mp h) (T.y n)
  rw [← T.step n] at z
  exact z

end Trace

end Parity251
#print axioms Parity251.Trace.dpos
#print axioms Parity251.Trace.qpos
#print axioms Parity251.Trace.hpos
#print axioms Parity251.Trace.cost
#print axioms Parity251.Trace.ratio
#print axioms Parity251.Trace.sign
#print axioms Parity251.Trace.balance
#print axioms Parity251.Trace.flat
