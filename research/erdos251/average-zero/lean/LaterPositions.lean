import Measurement

/-!
Deleting e labels can increase the label at each output position by
at most e ranks. This bounds both finite and infinitely continued
values at every input cut, including cuts after the last deletion.
-/
noncomputable section
namespace Average251
open Finset Remote251 Erase251 Zero251 Limit251
open Classical

variable {A : Finset ℕ} {m i : ℕ} {x : ℝ}

theorem shifted_rank (A : Finset ℕ) (i : ℕ) :
    i ≤ A.card + kept A i := by
  have a := card_le_card (inter_subset_right : range i ∩ A ⊆ A)
  have b := size_eq A i
  omega

theorem tail_order : Monotone T := by
  apply monotone_nat_of_le_succ
  intro j
  apply sub_nonneg.mp
  rw [progress]
  exact G_nonneg _

theorem shifted_walk (s : A ⊆ range m) (l : i ≤ m)
    (z : 0 ≤ walk A x m) (b : walk A x m ≤ T m) :
    0 ≤ walk A x i ∧ walk A x i ≤ T (A.card + kept A i) := by
  induction l using Nat.decreasingInduction with
  | self =>
    have q := size_eq A m
    rw [inter_eq_right.mpr s] at q
    rw [add_comm A.card,q]
    exact ⟨z,b⟩
  | of_succ j _ ih =>
    by_cases h : j ∈ A
    · simpa only [walk,kept,if_pos h] using ih
    · have v : (p j:ℝ) ≤ p (A.card+kept A j) := by
        exact_mod_cast p_strictMono.monotone (shifted_rank A j)
      rw [walk,kept,if_neg h,if_neg h,← Nat.add_assoc,orig] at ih
      constructor <;> linarith only [ih.1,ih.2,v,Nat.cast_nonneg (α:=ℝ) (p j)]

theorem complete_walk (s : A ⊆ range m) (i : ℕ) :
    0 ≤ walk A (front A m) i ∧ walk A (front A m) i ≤ T (A.card+kept A i) := by
  rcases le_total i m with l|l
  · apply shifted_walk s l
    · rw [terminal]
      exact (tail_height _).1
    · rw [terminal]
  · rw [stable_end s (s.trans (range_mono l)),terminal]
    exact ⟨(tail_height _).1,tail_order (shifted_rank A i)⟩

theorem measured_ceiling (a : A.card ≤ 262144) (l : i ≤ 2^32) :
    T (A.card+kept A i) ≤ (2:ℝ)^74 := by
  have r := kept_small A i
  have z : (↑(A.card+kept A i):ℝ)+2 ≤ 4300000000 := by
    exact_mod_cast (show A.card+kept A i+2 ≤ 4300000000 by omega)
  apply (tail_height _).2.trans
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) z 2)
    (by norm_num : (0:ℝ) ≤ 100))
  norm_num

end Average251
#print axioms Average251.shifted_walk
#print axioms Average251.complete_walk
#print axioms Average251.measured_ceiling
