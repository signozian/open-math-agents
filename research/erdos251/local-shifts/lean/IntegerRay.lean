import PulseError

/-!
A rational value eventually makes every successful approximation
exact. The converse uses the same estimate for the final tail.
-/
noncomputable section
namespace LocalShift251
open Remote251 Zero251 Info251 Filter

variable {r w e : ℕ} {z : ℤ} {W : ℕ → ℕ}

theorem Regular.near (h : Regular W) :
    ∀ᶠ r in atTop, ∀ e : ℕ, e ≤ W r → ∀ z : ℤ,
      |residual r (W r) e z| ≤ 2^(2*W r) → Near r (W r) e z := by
  filter_upwards [h.loss] with r t e b z g
  have u : |(residual r (W r) e z:ℝ)| ≤ 2^(2*W r) := by exact_mod_cast g
  have v := (abs_add_le _ _).trans (add_le_add u (t e b))
  rw [← residual_identity,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^(9*W r)),
    show 9*W r=7*W r+2*W r by omega,pow_add] at v
  unfold Near
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<2^(2*W r))
  linarith only [v]

theorem Regular.certify (h : Regular W) :
    ∀ᶠ r in atTop, ∀ e : ℕ, e ≤ W r → ∀ z : ℤ,
      (den r (W r) e:ℝ)*classicalTotal=z → |residual r (W r) e z| ≤ 2^(2*W r) := by
  filter_upwards [h.loss] with r t e b z eq
  have a := residual_identity r (W r) e z
  rw [eq,sub_self,mul_zero] at a
  have g : (residual r (W r) e z:ℝ) = -((2^e-1)*T (last r (W r))) := by
    linarith only [a]
  have u : |(residual r (W r) e z:ℝ)| ≤ 2^(2*W r) := by
    rw [g,abs_neg]
    exact t e b
  exact_mod_cast u

theorem Near.rigid {q : ℚ} (eq : classicalTotal = (q:ℝ))
    (b : 2*q.den < 2^(7*w)) (test : Near r w e z) :
    (den r w e:ℝ)*classicalTotal = z := by
  have u : (q.den:ℝ)*classicalTotal = q.num := by
    rw [eq,Rat.cast_def]
    field_simp [show (q.den:ℝ) ≠ 0 by exact_mod_cast q.den_nz]
  have y : (q.den:ℝ)*((den r w e:ℝ)*classicalTotal-z) =
      (((den r w e:ℤ)*q.num-q.den*z:ℤ):ℝ) := by
    push_cast
    rw [← u]
    ring
  have x : |(q.den:ℝ)*((den r w e:ℝ)*classicalTotal-z)| < 1 := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ 2^(7*w))
    have g := mul_le_mul_of_nonneg_left test (Nat.cast_nonneg (α:=ℝ) q.den)
    have hb : (2:ℝ)*q.den < 2^(7*w) := by exact_mod_cast b
    linarith only [hb,g]
  rw [y] at x
  rw [cast_zero x,Int.cast_zero] at y
  exact sub_eq_zero.mp ((mul_eq_zero.mp y).resolve_left
    (by exact_mod_cast q.den_nz))

end LocalShift251
#print axioms LocalShift251.Regular.near
#print axioms LocalShift251.Regular.certify
#print axioms LocalShift251.Near.rigid
