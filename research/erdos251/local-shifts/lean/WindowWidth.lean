import PairFinal

/-!
The length parameter can grow more slowly than the initial rank.
A width whose square reaches the rank suffices for the tail estimate.
-/
noncomputable section
namespace LocalShift251
open Remote251 Zero251 Filter

def Regular (W : ℕ → ℕ) : Prop :=
  (∀ᶠ r in atTop, r ≤ (W r)^2) ∧
  (∀ᶠ r in atTop, ∀ t : ℕ, r < t → t ≤ r+W r → W r ≤ W t ∧ W t ≤ 2*W r)

theorem linear_regular : Regular id := by
  constructor
  · filter_upwards [eventually_ge_atTop 1] with r h
    change r ≤ r^2
    nlinarith
  · exact Eventually.of_forall fun r t a b => by simp only [id_eq] at *; omega

theorem Regular.grows {W : ℕ → ℕ} (h : Regular W) : Tendsto W atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [h.1,eventually_gt_atTop (k^2)] with r a b
  exact le_of_not_gt fun y => (Nat.pow_le_pow_left y.le 2).not_gt (b.trans_le a)

theorem polynomial_cut :
    ∀ᶠ w : ℕ in atTop, ∀ r : ℕ, r ≤ w^2 → T (r+10*w) ≤ 2^w := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 4 (by norm_num : (1:ℝ)<2)
  have g : Tendsto (fun w : ℕ => 16900*((w:ℝ)^4/2^w)) atTop (nhds 0) := by
    simpa only [mul_zero] using h.const_mul 16900
  filter_upwards [eventually_ge_atTop 1, g.eventually_lt_const (by norm_num : (0:ℝ)<1)]
    with w hw sm r a
  have p : (1:ℝ) ≤ w := by exact_mod_cast hw
  have t : (r:ℝ) ≤ (w:ℝ)^2 := by exact_mod_cast a
  apply le_trans (tail_height _).2
  have b : ((r+10*w:ℕ):ℝ)+2 ≤ 13*(w:ℝ)^2 := by
    push_cast
    nlinarith
  have z := pow_le_pow_left₀ (show (0:ℝ) ≤ ((r+10*w:ℕ):ℝ)+2 by positivity) b 2
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at sm
  nlinarith only [z,sm]

end LocalShift251
#print axioms LocalShift251.linear_regular
#print axioms LocalShift251.Regular.grows
#print axioms LocalShift251.polynomial_cut
