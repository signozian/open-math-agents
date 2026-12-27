import CostClasses

/-!
Use two grids at low denominators, finitely many cut locations in
the middle range and the general separation bound thereafter.
-/
noncomputable section
namespace Average251
open Finset Remote251 Erase251 Zero251 Limit251
open Classical

variable {n k : ℕ} {F : Finset (Finset ℕ)}

theorem low_range (g : Measured) (hn : 2^32 ≤ n) (r : k ≤ 14592)
    (s : onList n F) (b : Ceiling n k F) :
    (∑ A ∈ F, weight (refSum n) A) ≤ 4 * rate k 7235 := by
  let P := fun A : Finset ℕ => k ≤ A.card
  have z (A : Finset ℕ) (a : A ∈ F) (E : Finset ℕ) (e : E ∈ F)
      (h : P A ↔ P E) : core n A = core n E :=
    two_parts hn (by omega) (s A a) (s E e) (b A a) (b E e) h
  rw [← sum_filter_add_sum_filter_not F P,show 4*rate k 7235 =
      2*rate k 7235+2*rate k 7235 by ring]
  apply add_le_add
  · exact light_heavy g hn r (fun A h => s A (mem_filter.mp h).1)
      (fun A h => b A (mem_filter.mp h).1)
      (fun A h E w => z A (mem_filter.mp h).1 E (mem_filter.mp w).1
        (iff_of_true (mem_filter.mp h).2 (mem_filter.mp w).2))
  · exact light_heavy g hn r (fun A h => s A (mem_filter.mp h).1)
      (fun A h => b A (mem_filter.mp h).1)
      (fun A h E w => z A (mem_filter.mp h).1 E (mem_filter.mp w).1
        (iff_of_false (mem_filter.mp h).2 (mem_filter.mp w).2))

theorem middle_range (hn : 2^32 ≤ n) (lo : 8 ≤ k) (r : k ≤ 45056)
    (s : onList n F) (b : Ceiling n k F) :
    (∑ A ∈ F, weight (refSum n) A) ≤ ((k:ℝ)+1)*pressure k := by
  have val (i : ℕ) (_ : i ∈ range (k+1)) :
      (∑ A ∈ F with route k i A, weight (refSum n) A) ≤ pressure k := by
    let V := F.filter (route k i)
    have sf : onList n V := fun A a => s A (mem_filter.mp a).1
    have bf : Ceiling n k V := fun A a => b A (mem_filter.mp a).1
    have uf : Unison n V := fun A a E e =>
      route_agree hn r (sf A a) (sf E e) (bf A a) (bf E e) (mem_filter.mp a).2 (mem_filter.mp e).2
    exact separated_power (by omega) lo (same_apart bf uf) (fits_image sf)
  simpa only [card_range,Nat.cast_add,Nat.cast_one] using
    count_groups (range (k+1)) (by omega : 32 ≤ n) s (route k) (fun A _ => routes k A) val

theorem upper_range (hn : 32 ≤ n) (lo : 8 ≤ 2*k)
    (s : onList n F) (b : Ceiling n k F) :
    (∑ A ∈ F, weight (refSum n) A) ≤ pressure (2*k) :=
  separated_power hn lo (farey_apart b) (fits_image s)

end Average251
#print axioms Average251.low_range
#print axioms Average251.middle_range
#print axioms Average251.upper_range
