import ShiftWords
import WindowWidth

/-!
The denominator of the approximant is a power of two times a short
odd multiplier. Keep the power of two separate for overlap estimates.
-/
noncomputable section
namespace LocalShift251
open Remote251 Zero251 Filter

def oddPart (e : ℕ) : ℕ := 2^e-1

def den (r w e : ℕ) : ℕ := 2^(r+w)*oddPart e

def Near (r w e : ℕ) (z : ℤ) : Prop :=
  (2:ℝ)^(7*w)*|(den r w e:ℝ)*classicalTotal-z| ≤ 2

theorem odd_pos {e : ℕ} (h : 0 < e) : 0 < oddPart e :=
  Nat.sub_pos_of_lt (Nat.one_lt_two_pow h.ne')

theorem den_pos (r w : ℕ) {e : ℕ} (h : 0 < e) : 0 < den r w e :=
  Nat.mul_pos (by positivity) (odd_pos h)

theorem den_cast (r w e : ℕ) :
    (den r w e:ℝ) = 2^(r+w)*((2:ℝ)^e-1) := by
  have b : 1 ≤ 2^e := Nat.one_le_pow e 2 (by decide)
  rw [den,oddPart,Nat.cast_mul,Nat.cast_sub b]
  push_cast
  rfl

theorem residual_identity (r w e : ℕ) (z : ℤ) :
    (2:ℝ)^(9*w)*((den r w e:ℝ)*classicalTotal-z) =
      (residual r w e z:ℝ)+(2^e-1)*T (last r w) := by
  have t : T (last r w) = 2^(9*w)*2^(r+w)*classicalTotal-pre (last r w) := by
    rw [T,← classicalTotal_eq,← pow_add,show 9*w+(r+w)=last r w by unfold last; omega]
  rw [residual,den_cast,t]
  push_cast
  ring

theorem Regular.loss {W : ℕ → ℕ} (g : Regular W) :
    ∀ᶠ r in atTop, ∀ e : ℕ, e ≤ W r →
      |((2:ℝ)^e-1)*T (last r (W r))| ≤ 2^(2*W r) := by
  filter_upwards [g.1,g.grows.eventually polynomial_cut] with r a b e c
  have lo : 0 ≤ (2:ℝ)^e-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have up : (2:ℝ)^e ≤ 2^(W r) := pow_le_pow_right₀ (by norm_num) c
  rw [abs_of_nonneg (mul_nonneg lo (tail_height _).1),two_mul,pow_add]
  exact mul_le_mul (by linarith) (b _ a) (tail_height _).1 (by positivity)

end LocalShift251
#print axioms LocalShift251.den_pos
#print axioms LocalShift251.residual_identity
#print axioms LocalShift251.Regular.loss
