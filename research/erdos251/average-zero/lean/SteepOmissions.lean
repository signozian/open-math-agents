import LinearCharge

/-!
Discard the omissions which cost at least one sixteenth. A remaining
omission forces a factor of eight of decay in the reference height.
-/
noncomputable section
namespace Average251
open Finset Remote251 Erase251 Zero251 Limit251
open Classical

def paid (n : ℕ) (A : Finset ℕ) :=
  A.filter fun i => 1/16 ≤ ratio (refSum n) i

def steep (n : ℕ) (A : Finset ℕ) := A \ paid n A

variable {n i j : ℕ} {A : Finset ℕ}

theorem paid_le (h : 32 ≤ n) (s : A ⊆ range n) :
    ((paid n A).card:ℝ)/16 ≤ cost (refSum n) A := by
  have a : paid n A ⊆ A := filter_subset _ _
  have b (i : ℕ) (hi : i ∈ paid n A) : fee (ratio (refSum n) i) = 1/16 :=
    min_eq_right (mem_filter.mp hi).2
  have u := sum_le_sum_of_subset_of_nonneg (f:=fun i => fee (ratio (refSum n) i)) a
    (fun i hi _ => le_min (ratio_bounds (prefix_pos h
      (show i+1 ≤ n from mem_range.mp (s hi)))).1.le (by norm_num))
  rw [sum_congr rfl b,sum_const,nsmul_eq_mul] at u
  unfold cost
  linarith only [u]

theorem paid_card (h : 32 ≤ n) (s : A ⊆ range n)
    (t : cost (refSum n) A ≤ 10752) : (paid n A).card ≤ 172032 := by
  have a : ((paid n A).card:ℝ) ≤ 172032 := by linarith only [paid_le h s,t]
  exact_mod_cast a

theorem more_kept (n i : ℕ) (A : Finset ℕ) :
    kept A i ≤ kept (steep n A) i ∧ kept (steep n A) i ≤ kept A i + (paid n A).card := by
  have a : range i ∩ steep n A ⊆ range i ∩ A :=
    inter_subset_inter (Subset.refl _) sdiff_subset
  have b : range i ∩ A ⊆ (range i ∩ steep n A) ∪ paid n A := by
    intro j hj
    obtain ⟨u,w⟩ := mem_inter.mp hj
    by_cases v : j ∈ paid n A
    · exact mem_union_right _ v
    · exact mem_union_left _ (mem_inter.mpr ⟨u,mem_sdiff.mpr ⟨w,v⟩⟩)
  have c := card_le_card a
  have e := (card_le_card b).trans (card_union_le _ _)
  have z := size_eq A i
  have w := size_eq (steep n A) i
  omega

theorem step_price (h : 32 ≤ n) (s : i < n) (A : Finset ℕ) :
    8*base (refSum n) (i+1) * (16:ℝ)^kept (steep n A) i ≤
      base (refSum n) i * (16:ℝ)^kept (steep n A) (i+1) := by
  rw [kept]
  split
  · next v =>
    have w := mem_sdiff.mp v
    have e : ratio (refSum n) i < 1/16 :=
      lt_of_not_ge fun u => w.2 (mem_filter.mpr ⟨w.1,u⟩)
    have z := prefix_pos h s.le
    rw [ratio,div_lt_iff₀ (by positivity)] at e
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith only [e]
  · rw [pow_succ]
    have u := mul_le_mul_of_nonneg_right (base_lt (refSum n) i).le
      (show (0:ℝ) ≤ (16:ℝ)^kept (steep n A) i by positivity)
    linarith only [u]

end Average251
#print axioms Average251.paid_card
#print axioms Average251.more_kept
#print axioms Average251.step_price
