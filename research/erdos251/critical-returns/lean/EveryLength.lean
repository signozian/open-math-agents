import PriceEnvelope

/-!
The spacing estimate at a bounded set of denominators extends
to all lengths and all radii. Only the reciprocal of the first
untested denominator remains as a possible constant term.
-/
noncomputable section
namespace Return251
open Finset Principal251
open Classical

def UniformRate (x : ℝ) (C B : ℕ) : Prop :=
  ∀ M : ℕ, 0 < M → ∀ r : ℝ, 0 ≤ r →
    (countZero x r M:ℝ)/M ≤ max (1/((B:ℝ)+1)) ((allowance C (min M B):ℝ)*r)

variable {C B M : ℕ} {x r : ℝ}

theorem LowPrice.uniform (h : LowPrice x C B) (d : 4 < C) :
    UniformRate x C B := by
  intro M l r v
  have m : (0:ℝ) < M := by exact_mod_cast l
  let c := (countZero x r M:ℝ)/M
  by_contra! bad
  have a : 1/((B:ℝ)+1) < c := (max_lt_iff.mp bad).1
  have b : (allowance C (min M B):ℝ)*r < c := (max_lt_iff.mp bad).2
  have p : 0 < c := lt_trans (by positivity) a
  have y := lt_of_le_of_lt (mul_le_mul_of_nonneg_right (room d _).le v) b
  apply (initial_envelope (x:=x) v y l _).not_ge
  · rw [show (M:ℝ)*c = countZero x r M by unfold c;field_simp]
  intro n s k w
  rcases le_or_gt n B with e|e
  · exact (Separated.hit (h n s e) (le_min k e) w).trans
      (mul_lt_mul_of_pos_left b (Nat.cast_pos.mpr s))
  have u : (B:ℝ)+1 ≤ n := by exact_mod_cast (show B+1 ≤ n from e)
  have f := (div_lt_iff₀ (by positivity : (0:ℝ) < B+1)).mp a
  rw [mul_comm] at f
  exact f.trans_le (mul_le_mul_of_nonneg_right u p.le)

theorem LowPrice.all_if_hit (h : LowPrice x C B) (d : 4 < C)
    (l : 0 < M) (v : 0 < r)
    (t : ∃ n : ℕ, 0 < n ∧ n ≤ B ∧ inside (n*x) r) :
    (countZero x r M:ℝ) < M*((allowance C (min M B):ℝ)*r) := by
  obtain ⟨k,p,b,w⟩ := t
  apply initial_envelope v.le (mul_lt_mul_of_pos_right (room d _) v) l
  intro n s a y
  rcases le_or_gt n B with f|f
  · exact Separated.hit (h n s f) (le_min a f) y
  have z := Separated.hit (h k p b) (le_min (by omega : k ≤ M) b) w
  exact z.trans_le (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show k ≤ n by omega) : (k:ℝ) ≤ n) (by positivity))

end Return251
#print axioms Return251.LowPrice.uniform
#print axioms Return251.LowPrice.all_if_hit
