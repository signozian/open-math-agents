import PairError

/-!
The scaled error at a signal gives a rational approximation. Two
compatible approximations in the same quadratic range agree exactly.
-/
noncomputable section
namespace Peak251
open Remote251 Zero251 Filter

def Close (e : ℕ) (z : ℤ) : Prop :=
  (2:ℝ)^(e^2)*|(factor e:ℝ)*classicalTotal-z| ≤ 2

variable {e a b : ℕ} {z w : ℤ}

theorem close_of_signal :
    ∀ᶠ e in atTop, ∀ z : ℤ, |scalar e z| ≤ 2^(6*e) → Close e z := by
  filter_upwards [tail_small] with e t z h
  have l : |(scalar e z:ℝ)| ≤ 2^(6*e) := by exact_mod_cast h
  have v := (abs_add_le _ _).trans (add_le_add l t)
  rw [← scalar_identity,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^(e^2+6*e)),
    pow_add (2:ℝ) (e^2) (6*e)] at v
  unfold Close
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<2^(6*e))
  linarith only [v]

theorem signal_of_exact :
    ∀ᶠ e in atTop, ∀ z : ℤ, Even z → (factor e:ℝ)*classicalTotal=z → Signal e := by
  filter_upwards [tail_small] with e t z ev eq
  refine ⟨z,ev,?_⟩
  have a := scalar_identity e z
  rw [eq,sub_self,mul_zero] at a
  have r : (scalar e z:ℝ) = -((2^e-1)*T (stop e)) := by linarith only [a]
  have q : |(scalar e z:ℝ)| ≤ 2^(6*e) := by rwa [r,abs_neg]
  exact_mod_cast q

theorem Close.cross (x : Close a z) (l : 5*b+3 ≤ a^2) :
    (factor b:ℝ)*|(factor a:ℝ)*classicalTotal-z| ≤ 1/4 := by
  have p : (factor b:ℝ) ≤ (2:ℝ)^(5*b) := by exact_mod_cast factor_bound b
  have q : (2:ℝ)^(5*b+3) ≤ 2^(a^2) := pow_le_pow_right₀ (by norm_num) l
  rw [pow_add] at q
  have g := mul_le_mul_of_nonneg_right
      (show 8*(factor b:ℝ) ≤ 2^(a^2) by linarith only [p,q])
      (abs_nonneg ((factor a:ℝ)*classicalTotal-z))
  unfold Close at x
  linarith only [g,x]

theorem locked (x : Close a z) (y : Close b w)
    (ha : 5*b+3 ≤ a^2) (hb : 5*a+3 ≤ b^2) :
    (factor b:ℝ)*z = (factor a:ℝ)*w := by
  have f := x.cross ha
  have g := y.cross hb
  rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (factor b)),← abs_mul] at f
  rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (factor a)),← abs_mul] at g
  have big := (abs_sub _ _).trans (add_le_add f g)
  have bnd : |(((factor b:ℤ)*z-(factor a:ℤ)*w:ℤ):ℝ)| < 1 := by
    push_cast
    rw [abs_lt]
    constructor <;> linarith only [(abs_le.mp big).1,(abs_le.mp big).2]
  have same := sub_eq_zero.mp (Info251.cast_zero bnd)
  exact_mod_cast same

end Peak251
#print axioms Peak251.close_of_signal
#print axioms Peak251.signal_of_exact
#print axioms Peak251.locked
