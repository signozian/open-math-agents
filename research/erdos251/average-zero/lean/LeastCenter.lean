import MeanGrid

/-!
The least multiplier is the reduced denominator of its center.
This follows by subtracting a whole number of copies of the center,
without computing a greatest common divisor of signed integers.
-/
noncomputable section
namespace Average251
open Finset Remote251 Erase251 Zero251 Limit251
open Classical

def clears (m : ℕ) (x : ℝ) := ∃ z : ℤ, (m:ℝ)*x=z

def numerator (n : ℕ) (A : Finset ℕ) : ℤ :=
  Classical.choose (first_spec n A).2
def aim (n : ℕ) (A : Finset ℕ) : ℝ := (numerator n A:ℝ)/first n A

variable {n m b : ℕ} {A : Finset ℕ} {x y : ℝ}

theorem first_pos (n : ℕ) (A : Finset ℕ) : 0 < first n A := (first_spec n A).1

theorem aim_cleared (n : ℕ) (A : Finset ℕ) : clears (first n A) (aim n A) := by
  have p := first_pos n A
  exact ⟨numerator n A,mul_div_cancel₀ _ (by positivity)⟩

theorem distance_to_aim (n : ℕ) (A : Finset ℕ) :
    (first n A:ℝ)*|truncated A (2*n)-aim n A| ≤ radius n/4 := by
  have p := first_pos n A
  rw [← abs_of_nonneg (Nat.cast_nonneg (first n A) : (0:ℝ) ≤ first n A),← abs_mul]
  have v : |(first n A:ℝ)*truncated A (2*n)-numerator n A| ≤ radius n/4 :=
    Classical.choose_spec (first_spec n A).2
  rwa [mul_sub,aim,mul_div_cancel₀ _ (by positivity)]

theorem close_aim (n : ℕ) (A : Finset ℕ) :
    |truncated A (2*n)-aim n A| ≤ radius n/4 :=
  (le_mul_of_one_le_left (abs_nonneg _)
    (by exact_mod_cast first_pos n A : (1:ℝ) ≤ first n A)).trans (distance_to_aim n A)

theorem clears.scale (c : clears b x) (h : b ∣ m) : clears m x := by
  obtain ⟨z,v⟩ := c
  obtain ⟨k,rfl⟩ := h
  refine ⟨k*z,?_⟩
  push_cast
  rw [mul_comm (b:ℝ),mul_assoc,v]

theorem least_clears (c : clears m (aim n A)) : first n A ∣ m := by
  obtain ⟨a,e⟩ := c
  obtain ⟨b,w⟩ := aim_cleared n A
  let d := first n A
  have p : 0 < d := first_pos n A
  have q := Nat.mod_lt m p
  apply Nat.dvd_of_mod_eq_zero
  by_contra h
  have r : (m:ℝ) = ↑(m%d)+(d:ℝ)*↑(m/d) := by exact_mod_cast (Nat.mod_add_div m d).symm
  have z : (↑(m%d):ℝ)*aim n A = ↑(a-((m/d:ℕ):ℤ)*b) := by
    have v := congrArg (fun t : ℝ => t*aim n A) r
    change (d:ℝ)*aim n A = b at w
    rw [Int.cast_sub,Int.cast_mul,Int.cast_natCast]
    linarith only [v,e,congrArg (fun t : ℝ => ((m/d:ℕ):ℝ)*t) w]
  apply q.not_ge
  refine first_le ⟨Nat.pos_of_ne_zero h,a-((m/d:ℕ):ℤ)*b,?_⟩
  rw [← z,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact (mul_le_mul_of_nonneg_right
    (by exact_mod_cast q.le : (↑(m%d):ℝ) ≤ first n A)
    (abs_nonneg _)).trans (distance_to_aim n A)

end Average251
#print axioms Average251.distance_to_aim
#print axioms Average251.close_aim
#print axioms Average251.least_clears
