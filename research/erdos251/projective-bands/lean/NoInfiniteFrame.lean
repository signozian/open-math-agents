import ExactPower

/-!
A fixed frame cannot track arbitrarily late unedited prefixes.
Its denominator grows at most as 2^n, whereas the exact
denominator of the finite value is 2^(2n).
-/
noncomputable section
namespace Projective251
open Finset Remote251 Erase251 Zero251 Limit251 Average251 Interval251
open Classical

variable {n : ℕ} {c : Point} {F : Frame}

theorem ref_limits (n : ℕ) : 0 ≤ refSum n ∧ refSum n ≤ classicalTotal := by
  have s := (stop_cap ∅ n).1
  rw [bare_value] at s
  exact ⟨by unfold refSum truncated;positivity,sub_nonneg.mp s⟩

theorem basic_price (n : ℕ) : 2^n ≤ lengthAt n := by
  exact Nat.le_mul_of_pos_right _ (pow_pos (size_pos n) 4)

theorem Point.close (h : c.tracks n) : (2:ℝ)^n*|refSum n-c.value| ≤ 1 := by
  have a := h.2
  have r := c.pos
  rw [← c.cancel,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) c.q),
    ← mul_assoc] at a
  have v : (2:ℝ)^n ≤ lengthAt n*(c.q:ℝ) := by
    exact_mod_cast (basic_price n).trans (Nat.le_mul_of_pos_right _ r)
  exact (mul_le_mul_of_nonneg_right v (abs_nonneg _)).trans a

theorem Point.bound (h : c.tracks n) : |c.value| ≤ 1+|classicalTotal| := by
  have b : |refSum n-c.value| ≤ 1 :=
    (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans (Point.close h)
  have u := abs_sub_abs_le_abs_sub c.value (refSum n)
  rw [abs_sub_comm c.value (refSum n),abs_of_nonneg (ref_limits n).1] at u
  linarith only [b,u,(ref_limits n).2,le_abs_self classicalTotal]

def Frame.limit (F : Frame) : ℝ :=
   16*(|(F.A:ℝ)| * (1+|classicalTotal|)+|(F.B:ℝ)|)

theorem Frame.price (h : 0 < n) (v : c.tracks n)
    (g : F.good ≠ 0) (p : F.on (refSum n) c.value) : (2:ℝ)^n ≤ F.limit := by
  have r := high_cost h g p
  have y := abs_add_le ((F.A:ℝ)*c.value) (F.B:ℝ)
  rw [abs_mul] at y
  have z : |F.lo c.value| ≤ |(F.A:ℝ)| * (1+|classicalTotal|)+|(F.B:ℝ)| :=
    y.trans (add_le_add_left (mul_le_mul_of_nonneg_left (Point.bound v) (abs_nonneg _)) _)
  have a := mul_le_mul z (by exact_mod_cast v.1 : (c.q:ℝ) ≤ 16*2^n)
    (Nat.cast_nonneg _) (by positivity)
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^n)
  rw [two_mul,pow_add] at r
  unfold limit
  linarith only [r,a]

theorem Frame.impossible (g : F.good ≠ 0) (N : ℕ) (f : ℕ → Point)
    (v : ∀ n ≥ N, (f n).tracks n ∧ F.on (refSum n) (f n).value) : False := by
  obtain ⟨k,s⟩ := exists_nat_gt F.limit
  obtain ⟨a,b⟩ := v (N+k+1) (by omega)
  have p := price (by omega) a g b
  have t : (k:ℝ) < 2^(N+k+1) := by
    exact_mod_cast (show k < N+k+1 by omega).trans (Nat.lt_two_pow_self (n:=N+k+1))
  exact t.not_ge (p.trans s.le)

end Projective251
#print axioms Projective251.ref_limits
#print axioms Projective251.basic_price
#print axioms Projective251.Point.close
#print axioms Projective251.Point.bound
#print axioms Projective251.Frame.price
#print axioms Projective251.Frame.impossible
