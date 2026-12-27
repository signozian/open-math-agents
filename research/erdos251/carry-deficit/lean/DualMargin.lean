import FixedZeroRatio
import ClosedBound

/-!
Recover a quantitative distance from every denominator in a
finite range, using the same long word as the closed bound.
-/
noncomputable section
namespace Carry251
open Remote251 Collision251

structure Protected (x : ℝ) (a c B k : ℕ) : Prop where
  left : 1 ≤ (2:ℝ)^k*(c-a*x)
  right : B*((2:ℝ)^k*(c-a*x))+1 ≤ 2^k

variable {x : ℝ} {i a c B k m H w : ℕ}

theorem protect (hw : Collision251.word i k=w)
    (ht : T (i+k) ≤ (H:ℝ)) (h : a*(w+H)<2^k*c)
    (l : B*(2^k*c)<2^k+B*(a*w)) : Protected (T i) a c B k := by
  have eq : (2:ℝ)^k*T i = (w:ℝ)+T (i+k) := by
    rw [Collision251.word_tail,hw]
    push_cast
    rfl
  have top : (a:ℝ)*(w+(H:ℝ))+1 ≤ 2^k*c := by exact_mod_cast Nat.succ_le_of_lt h
  have bot : (B:ℝ)*(2^k*(c:ℝ))+1 ≤ 2^k+B*(a*(w:ℝ)) := by
    exact_mod_cast Nat.succ_le_of_lt l
  constructor
  · rw [mul_sub,mul_left_comm _ (a:ℝ),eq]
    linarith only [top,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) a)]
  · rw [mul_sub,mul_left_comm _ (a:ℝ),eq]
    linarith only [bot,mul_nonneg (by positivity : 0 ≤ (B:ℝ)*a)
      (Zero251.tail_height (i+k)).1]

theorem Protected.separation (v : Protected x a c B k) (p : 0 < m) (l : m ≤ B)
    (z : ℤ) : 1 ≤ (2:ℝ)^k*a*|(m:ℝ)*x-z| := by
  let u := (2:ℝ)^k*(c-a*x)
  have mp : (1:ℝ) ≤ m := by exact_mod_cast p
  have ml : (m:ℝ) ≤ B := by exact_mod_cast l
  have pos : 1 ≤ u := v.left
  have small : B*u+1 ≤ (2:ℝ)^k := v.right
  have lo : 1 ≤ m*u := one_le_mul_of_one_le_of_one_le mp pos
  have hi : m*u+1 ≤ (2:ℝ)^k :=
    le_trans (add_le_add_left (mul_le_mul_of_nonneg_right ml
      (by linarith only [pos] : 0 ≤ u)) _) small
  let d : ℤ := (m:ℤ)*c-a*z
  have eq : (2:ℝ)^k*a*(m*x-z) = 2^k*(d:ℝ)-m*u := by
    unfold d u
    push_cast
    ring
  rw [← abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^k*a),← abs_mul,eq]
  rcases le_or_gt d 0 with r|r
  · have y := mul_nonpos_of_nonneg_of_nonpos (by positivity : (0:ℝ) ≤ 2^k)
      (by exact_mod_cast r : (d:ℝ) ≤ 0)
    exact le_trans (by linarith only [lo,y]) (neg_le_abs _)
  · have y := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ d by
      exact_mod_cast (show 1 ≤ d from r)) (by positivity : (0:ℝ) ≤ 2^k)
    exact le_trans (by linarith only [hi,y]) (le_abs_self _)

end Carry251
#print axioms Carry251.protect
#print axioms Carry251.Protected.separation
