import PrimitiveReturn
import EndSigns

/-!
The same odd denominator can maximize return frequency in both
normalizations. The larger product has half as many full copies.
-/
noncomputable section
namespace Principal251
open Finset
open Classical

structure ReturnCheck (W H Q B p q : ℕ) : Prop where
  odd : Odd q
  coprime : q.Coprime p
  above : 14*q < B
  below : B < 15*q
  accepts : 37*B*Q*p ≤ Q+37*B*q*W
  rejects : Q+38*B*q*(W+H) < 38*B*Q*p

variable {W H Q B p q : ℕ} {x : ℝ}

theorem ReturnCheck.which (g : ReturnCheck W H Q B p q) : 0 < q ∧ B/q=14 := by
  have e := g.below
  have f := g.above
  have r : 0 < q := by omega
  have a := (Nat.le_div_iff_mul_le r).mpr f.le
  have b := (Nat.div_lt_iff_lt_mul r).mpr e
  exact ⟨r,by omega⟩

theorem ReturnCheck.bounds (g : ReturnCheck W H Q B p q) (h : Box x W H Q) :
    37*((p:ℝ)-q*x) ≤ 1/B ∧ 1/B < 38*((p:ℝ)-q*x) := by
  have a : 37*(B:ℝ)*Q*p ≤ Q+37*(B:ℝ)*q*W := by exact_mod_cast g.accepts
  have b : (Q:ℝ)+38*(B:ℝ)*q*(W+H) < 38*(B:ℝ)*Q*p := by exact_mod_cast g.rejects
  have y : (0:ℝ) < Q := Nat.cast_pos.mpr h.1
  have v : (0:ℝ) < B := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by have := g.above;omega))
  have e : (B:ℝ)*Q*(1/B)=Q := by field_simp
  constructor
  · apply le_of_mul_le_mul_left _ (mul_pos v y)
    have r := mul_le_mul_of_nonneg_left h.2.1 (by positivity : (0:ℝ) ≤ (B:ℝ)*q)
    linarith only [a,e,r]
  apply lt_of_mul_lt_mul_left _ (mul_pos v y).le
  have r := mul_le_mul_of_nonneg_left h.2.2 (by positivity : (0:ℝ) ≤ (B:ℝ)*q)
  linarith only [b,e,r]

theorem ReturnCheck.profiles (g : ReturnCheck W H Q B p q) (h : Box x W H Q) :
    Profile x (1/B) q 37 ∧ Profile (2*x) (1/B) q 18 := by
  have a := g.which.1
  have e := g.above
  have k : (4:ℝ) ≤ B := by exact_mod_cast (show 4 ≤ B by omega)
  have u := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<4) k
  have l : (0:ℝ) < B := by linarith only [k]
  have y : 3*(q:ℝ)*(1/B) < 1 := by
    rw [← mul_div_assoc,mul_one,div_lt_one l]
    exact_mod_cast (show 3*q < B by omega)
  obtain ⟨r,t⟩ := g.bounds h
  constructor
  · apply upper_profile g.coprime a (by positivity) u y (by decide)
    · exact_mod_cast r
    push_cast
    linarith only [t]
  apply upper_profile ((Nat.coprime_two_right.mpr g.odd).mul_right g.coprime) a
    (by positivity) u y (by decide)
  all_goals
    push_cast
    linarith only [r,t,show (0:ℝ) < 1/B by positivity]

end Principal251
#print axioms Principal251.ReturnCheck.which
#print axioms Principal251.ReturnCheck.bounds
#print axioms Principal251.ReturnCheck.profiles
