import FixedTail

/-!
At a possible first disagreement, the unedited continuation gives
a common reference. One omission changes it by at least half a unit
in its local scale. The final tail bounds all possible changes.
-/
noncomputable section
namespace Zero251
open Remote251 Erase251 Finset

def radius (n : ℕ) : ℝ := 1 / (2:ℝ)^n

theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

theorem radius_anti {i j : ℕ} (le : i ≤ j) : radius j ≤ radius i :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) le)

theorem radius_sum (i j : ℕ) : radius (i+j) = radius i * radius j := by
  rw [radius,radius,radius,pow_add]
  ring

theorem radius_next (i : ℕ) : radius (i+1) = radius i / 2 := by
  rw [radius_sum]
  simp [radius,div_eq_mul_inv]

def cap (n : ℕ) : ℕ := 100*(2*n+2)^2

theorem cap_upper (n : ℕ) : T (2*n) ≤ (cap n:ℝ) := by
  have h := (tail_height (2*n)).2
  unfold cap
  push_cast at h ⊢
  exact h

variable {A : Finset ℕ} {i n : ℕ}

theorem front_valid (v : A ⊆ range (2*n)) :
    Valid A (front A (2*n)) (2*n) := ⟨v,(terminal _ _).ge⟩

theorem prior_value (v : A ⊆ range (2*n)) (hi : i ≤ 2*n) :
    walk A (front A (2*n)) i ≤ T (2*n) := by
  have h := front_valid v
  induction hi using Nat.decreasingInduction with
  | self => exact (terminal _ _).le
  | of_succ j hj ih => exact (h.advance hj).trans ih

theorem shifted (A : Finset ℕ) (x : ℝ) (i : ℕ) :
    x - front A i = excess A x i * radius (kept A i) := by
  unfold excess radius front
  rw [expand_walk]
  field_simp
  ring

theorem front_cap (v : A ⊆ range (2*n)) (hi : i ≤ 2*n) :
    front A (2*n) - front A i ≤ cap n * radius (kept A i) := by
  rw [shifted]
  exact mul_le_mul_of_nonneg_right
    ((sub_le_self _ (tail_height i).1).trans ((prior_value v hi).trans (cap_upper n)))
    (radius_pos _).le

theorem front_min (v : A ⊆ range (2*n)) (hi : i ∈ A) :
    radius (kept A i)/2 ≤ front A (2*n) - front A i := by
  rw [shifted]
  have h : (1:ℝ) ≤ g i := by exact_mod_cast g_pos i
  have l : (1:ℝ)/2 ≤ excess A (front A (2*n)) i :=
    le_trans (by linarith only [h] : (1:ℝ)/2 ≤ (g i:ℝ)/2) ((front_valid v).ge_gap hi)
  linarith only [mul_le_mul_of_nonneg_right l (radius_pos (kept A i)).le]

theorem stop_cap (A : Finset ℕ) (n : ℕ) :
    0 ≤ front A (2*n) - truncated A (2*n) ∧
    front A (2*n) - truncated A (2*n) ≤ cap n * radius (kept A (2*n)) := by
  rw [split_tail,add_sub_cancel_left,radius,mul_one_div]
  exact ⟨div_nonneg (tail_height _).1 (by positivity),
    div_le_div_of_nonneg_right (cap_upper _) (by positivity)⟩

end Zero251
#print axioms Zero251.prior_value
#print axioms Zero251.front_cap
#print axioms Zero251.front_min
#print axioms Zero251.stop_cap
