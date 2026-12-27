import PairCode

/-!
Uniform control of the unchanged part beyond the finite comparison.
All signs are kept explicit when passing from integer numerators to reals.
-/
noncomputable section
namespace Peak251
open Remote251 Zero251 Filter

theorem factor_pos {e : ℕ} (p : 0 < e) : 0 < factor e := by
  have u : 1 < 2^e := Nat.one_lt_two_pow p.ne'
  exact Nat.mul_pos (by positivity) (by omega)

theorem factor_bound (e : ℕ) : factor e ≤ 2^(5*e) := by
  rw [factor,show 5*e = 4*e+e by omega,pow_add]
  exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)

theorem factor_real (e : ℕ) :
    (factor e:ℝ) = 2^(4*e)*((2:ℝ)^e-1) := by
  have b : 1 ≤ 2^e := Nat.one_le_pow e 2 (by decide)
  rw [factor,Nat.cast_mul,Nat.cast_sub b]
  push_cast
  rfl

theorem scalar_identity (e : ℕ) (z : ℤ) :
    (2:ℝ)^(e^2+6*e)*((factor e:ℝ)*classicalTotal-z) =
      (scalar e z:ℝ) + (2^e-1)*T (stop e) := by
  have t : T (stop e) = 2^(e^2+6*e)*2^(4*e)*classicalTotal - pre (stop e) := by
    rw [T,← classicalTotal_eq,← pow_add,show e^2+6*e+4*e = stop e by unfold stop; omega]
  rw [scalar,t,factor_real]
  push_cast
  ring

theorem tail_small :
    ∀ᶠ e : ℕ in atTop, |((2:ℝ)^e-1)*T (stop e)| ≤ 2^(6*e) := by
  have t := tendsto_pow_const_div_const_pow_of_one_lt 4 (by norm_num : (1:ℝ)<2)
  have f : Tendsto (fun e : ℕ => 16900*((e:ℝ)^4/2^e)) atTop (nhds 0) := by
    simpa only [mul_zero] using t.const_mul 16900
  filter_upwards [eventually_ge_atTop 1, f.eventually_lt_const (by norm_num : (0:ℝ)<1)]
    with e hp sm
  have p : (1:ℝ) ≤ e := by exact_mod_cast hp
  have u : T (stop e) ≤ 16900*(e:ℝ)^4 := by
    apply le_trans (tail_height _).2
    have q : (stop e:ℝ)+2 ≤ 13*(e:ℝ)^2 := by
      unfold stop
      push_cast
      nlinarith
    have z := pow_le_pow_left₀ (show (0:ℝ) ≤ stop e + 2 by positivity) q 2
    nlinarith only [z]
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at sm
  have l : 0 ≤ (2:ℝ)^e-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  rw [abs_of_nonneg (mul_nonneg l (tail_height _).1)]
  calc
    _ ≤ (2:ℝ)^e*2^e :=
      mul_le_mul (by linarith) (u.trans sm.le) (tail_height _).1 (by positivity)
    _ ≤ 2^(6*e) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

end Peak251
#print axioms Peak251.factor_pos
#print axioms Peak251.factor_bound
#print axioms Peak251.scalar_identity
#print axioms Peak251.tail_small
