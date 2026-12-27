import RequiredResidue

/-!
A short numerator determined by the comparison stays in the interior
of the allowable value interval. Only the scaled labels enter here.
-/
noncomputable section
namespace Peak251
open Remote251 Zero251 Info251 Filter

def scaled (z : ℤ) (i : ℕ) := (z:ℝ)/2^i

theorem quotient_identity {P K Q : ℤ} {e : ℕ} (s : solves e P K Q) :
    2^(2*e)*(scaled Q e-scaled P (2*e)) =
      (factor e*classicalTotal-K)- (2^e-1)*T (4*e) := by
  have eq : (2:ℝ)^e*Q = P + (2^e-1)*(pre (4*e):ℝ)-K := by
    unfold solves at s
    exact_mod_cast s
  have y : (2:ℝ)^(2*e)*scaled Q e = 2^e*Q := by
    rw [scaled,two_mul,pow_add,mul_assoc,mul_div_cancel₀ _ (by positivity)]
  rw [mul_sub,y,scaled,mul_div_cancel₀ _ (by positivity),factor_real,T,← classicalTotal_eq]
  linarith only [eq]

theorem quotient_bound {P K Q : ℤ} {e : ℕ} (s : solves e P K Q) (g : Close e K) :
    |scaled Q e-scaled P (2*e)| ≤ scale e 1 := by
  have a : |(factor e:ℝ)*classicalTotal-K| ≤ 2 := by
    refine le_trans ?_ g
    exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by norm_num))
  have b : T (4*e) ≤ (cap (3*e):ℝ) := by
    apply le_trans (tail_height _).2
    unfold cap
    push_cast
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply pow_le_pow_left₀ (by positivity)
    linarith [Nat.cast_nonneg (α:=ℝ) e]
  have c : |((2:ℝ)^e-1)*T (4*e)| ≤ 2^e*cap (3*e) := by
    have x : 0 ≤ (2:ℝ)^e-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    rw [abs_of_nonneg (mul_nonneg x (tail_height _).1)]
    exact mul_le_mul (by linarith) b (tail_height _).1 (by positivity)
  have f := (abs_sub _ _).trans (add_le_add a c)
  rw [← quotient_identity s,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^(2*e)),
    show (2:ℝ)^(2*e) = 2^e*2^e by rw [two_mul,pow_add]] at f
  have u : (1:ℝ) ≤ cap (3*e) := by
    unfold cap
    push_cast
    nlinarith [Nat.cast_nonneg (α:=ℝ) e]
  have v := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
    (n:=e)) u
  rw [scale,radius,mul_one_div,le_div_iff₀ (by positivity),Nat.cast_one]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<2^e)
  linarith only [f,v]

theorem quotient_near :
    ∀ᶠ e in atTop, ∀ P K Q : ℤ, solves e P K Q → Close e K →
      |scaled P (2*e)-T 1| ≤ 1/4 → |scaled Q e-T 1| ≤ 1/2 := by
  filter_upwards [(scale_small 1).eventually_lt_const (by norm_num : (0:ℝ)<1/4)]
    with e low P K Q s g b
  refine (abs_sub_le _ (scaled P (2*e)) _).trans ?_
  linarith only [quotient_bound s g,low,b]

end Peak251
#print axioms Peak251.quotient_identity
#print axioms Peak251.quotient_bound
#print axioms Peak251.quotient_near
