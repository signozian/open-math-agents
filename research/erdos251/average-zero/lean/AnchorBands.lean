import AnchorLight

/-!
Control the first 2048 bits of denominators on the restricted
mask family with the fully checked anchor.
-/
noncomputable section
namespace Average251
open Finset Remote251 Erase251 Zero251 Limit251
open Classical

variable {n i k : ℕ} {F : Finset (Finset ℕ)}

theorem high_to_low (h : 32 ≤ n) (b : Ceiling n k F) (p : onList n F)
    (u : Unison n F) (v : ∀ A ∈ F, 10752 < cost (refSum n) A) :
    (∑ A ∈ F, weight (refSum n) A) ≤ rate k 1053 :=
  (high_cost_rate h p b u v).trans (div_le_div_of_nonneg_left (by positivity)
    (by positivity) (pow_le_pow_right₀ (by norm_num) (by decide)))

theorem locked_range (s : Anchor i) (hn : 42000000000000000 ≤ n)
    (r : k ≤ 2048) (b : Ceiling n k F) (p : onList n F) (l : locked i F) :
    (∑ A ∈ F, weight (refSum n) A) ≤ 3 * rate k 1053 := by
  let P := fun A : Finset ℕ => cost (refSum n) A ≤ 10752
  let O := fun A : Finset ℕ => k ≤ A.card
  let T := F.filter (fun A => ¬P A)
  have u : onList n T := fun A h => p A (mem_filter.mp h).1
  have v : Ceiling n k T := fun A h => b A (mem_filter.mp h).1
  have w : ∀ A ∈ T, 10752 < cost (refSum n) A :=
    fun _ h => lt_of_not_ge (mem_filter.mp h).2
  have z (A : Finset ℕ) (a : A ∈ T) (E : Finset ℕ) (e : E ∈ T)
      (h : O A ↔ O E) : core n A = core n E :=
    two_parts (by omega) (by omega) (u A a) (u E e) (v A a) (v E e) h
  rw [← sum_filter_add_sum_filter_not F P,show 3*rate k 1053 =
      rate k 1053+(rate k 1053+rate k 1053) by ring]
  apply add_le_add
  · exact locked_light s hn r (fun A h => b A (mem_filter.mp h).1)
      (fun A h => p A (mem_filter.mp h).1)
      (fun _ h => (mem_filter.mp h).2) (fun A h => l A (mem_filter.mp h).1)
  change (∑ A ∈ T, weight (refSum n) A) ≤ _
  rw [← sum_filter_add_sum_filter_not T O]
  apply add_le_add
  · exact high_to_low (by omega : 32 ≤ n) (fun A h => v A (mem_filter.mp h).1)
      (fun A h => u A (mem_filter.mp h).1)
      (fun A h E f => z A (mem_filter.mp h).1 E (mem_filter.mp f).1
        (iff_of_true (mem_filter.mp h).2 (mem_filter.mp f).2))
      (fun A h => w A (mem_filter.mp h).1)
  · exact high_to_low (by omega : 32 ≤ n) (fun A h => v A (mem_filter.mp h).1)
      (fun A h => u A (mem_filter.mp h).1)
      (fun A h E f => z A (mem_filter.mp h).1 E (mem_filter.mp f).1
        (iff_of_false (mem_filter.mp h).2 (mem_filter.mp f).2))
      (fun A h => w A (mem_filter.mp h).1)

def restricted (n i k : ℕ) :=
  (binSet n k).filter (fun A => fresh A i 8192)
def reservedDue (n i k : ℕ) := ∑ A ∈ restricted n i k, bill n A

theorem sub_due (hn : 32 ≤ n) (i k : ℕ) : reservedDue n i k ≤ due n k := by
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ h _ =>
    div_nonneg (weights_ok hn (bin_inside n k) h) (Nat.cast_nonneg _))

theorem charge_locked (s : Anchor i) (hn : 42000000000000000 ≤ n)
    (r : k ≤ 2048) : reservedDue n i k ≤ 6/(2:ℝ)^1053 := by
  have a : onList n (restricted n i k) := fun A h => bin_inside n k A (mem_filter.mp h).1
  have b : Ceiling n k (restricted n i k) := fun A h => bin_ceiling n k A (mem_filter.mp h).1
  have c : locked i (restricted n i k) := fun _ h => (mem_filter.mp h).2
  have w := locked_range s hn r b a c
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^k)
  rw [reservedDue,mul_sum]
  apply le_trans _ (le_trans (mul_le_mul_of_nonneg_left w (by norm_num : (0:ℝ) ≤ 2)) _)
  · rw [mul_sum]
    apply sum_le_sum
    intro A ha
    have p := first_pos n A
    have e : (2:ℝ)^k ≤ 2*first n A := by exact_mod_cast bin_lower (mem_filter.mp ha).1
    rw [bill,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right e (weights_ok (by omega) a ha)]
  · rw [rate,← mul_assoc,show (2:ℝ)*3=6 by norm_num,← mul_div_assoc,← mul_div_assoc,
      mul_comm (6:ℝ)]

end Average251
#print axioms Average251.locked_range
#print axioms Average251.sub_due
#print axioms Average251.charge_locked
