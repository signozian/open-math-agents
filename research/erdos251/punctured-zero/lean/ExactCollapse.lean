import IntegerIsolation

/-!
At every fixed positive multiplier, the finite zero test is eventually
exact for all the allowed block lengths and candidate integers at once.
-/
noncomputable section
namespace Info251
open Remote251 Zero251 Filter

variable {i h d : ℕ} {z : ℤ}

theorem pass_bounds (p : 0 < i) (r : h ≤ i) (test : Pass i h d z)
    (size : |(z:ℝ)| ≤ 3*cap (3*i)) :
    ∃ w : ℤ, |(d:ℝ)*classicalTotal-w| ≤ scale i d ∧
      |(2:ℝ)^(i+1)*(d*joined i h z-w)| ≤ scale i d := by
  obtain ⟨w,a⟩ := pass_close p r test
  let V : ℝ := 2^(i+1)*((d:ℝ)*joined i h z-w)
  have b : |V| ≤ 2*d*cap (3*i)*radius (2*i) := by
    rw [radius,mul_one_div,le_div_iff₀ (by positivity)]
    unfold V
    rw [pow_add,mul_comm ((2:ℝ)^(i+1)),mul_assoc,abs_mul,
      abs_of_pos (by positivity : (0:ℝ)<2^(2*i))] at a
    rwa [mul_comm] at a
  have c : |V| ≤ 2*d*cap (3*i) := by
    have small : radius (2*i) ≤ 1 := by
      simpa only [radius,pow_zero,one_div_one] using
        radius_anti (show 0 ≤ 2*i from Nat.zero_le _)
    exact b.trans (mul_le_of_le_one_right (by positivity) small)
  have f : |V| ≤ scale i d := by
    refine b.trans (mul_le_mul ?_ (radius_anti (by omega)) (radius_pos _).le (by positivity))
    gcongr
    norm_num
  have e : 2^(i+1)*((d:ℝ)*classicalTotal - w) =
      V - d*((z:ℝ)-collapse i h) := by
    unfold V
    linear_combination -(d:ℝ) * joined_exact i h z
  have g : |(2:ℝ)^(i+1)*(d*classicalTotal - w)| ≤ 8*d*cap (3*i) := by
    rw [e]
    apply le_trans (abs_sub _ _)
    rw [abs_mul (d:ℝ) ((z:ℝ)-collapse i h),abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) d)]
    have l := mul_le_mul_of_nonneg_left
      ((abs_sub _ _).trans (add_le_add size (collapse_bound p r)))
      (Nat.cast_nonneg (α:=ℝ) d)
    linarith only [c,l]
  rw [abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^(i+1)),pow_succ] at g
  refine ⟨w,?_,f⟩
  rw [scale,radius,mul_one_div,le_div_iff₀ (by positivity)]
  linarith only [g,show (0:ℝ) ≤ d*(cap (3*i):ℝ) by positivity]

theorem exact_collapse {d : ℕ} (hd : 0 < d) :
    ∀ᶠ i in atTop, ∀ h ≤ i, ∀ z : ℤ, |(z:ℝ)| ≤ 3*cap (3*i) →
      (Pass i h d z ↔ Grid d ∧ (z:ℝ) = collapse i h) := by
  obtain ⟨ε,ep,el,iso⟩ := integer_isolation (d*classicalTotal)
  filter_upwards [eventually_gt_atTop 0,(scale_small d).eventually_lt_const ep]
    with i p bound h r z size
  constructor
  · intro test
    obtain ⟨w,b,c⟩ := pass_bounds p r test size
    have grid := iso w (b.trans_lt bound)
    refine ⟨⟨w,grid⟩,center_isolation hd ⟨w,grid⟩ i h z ?_⟩
    rw [← grid,← mul_sub,mul_left_comm,joined_exact] at c
    exact (c.trans_lt bound).trans_le el
  · rintro ⟨grid,e⟩
    exact exact_pass p r ((joined_iff ..).mpr e) grid

end Info251
#print axioms Info251.pass_bounds
#print axioms Info251.exact_collapse
