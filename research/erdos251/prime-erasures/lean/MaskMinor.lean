import SeparatedMinor
import ClosedNumerator

/-!
At a position where the masks differ, their coefficients differ by
at least the smallest nonzero coefficient. This separation works
for every real base greater than one.
-/
noncomputable section
namespace Erase251
open Finset

def coeff (b : ℝ) (A : Finset ℕ) (i : ℕ) :=
  if i ∈ A then 0 else 1 / b^(kept A i+1)

def alphabet (b : ℝ) (u : ℕ) :=
  insert (0:ℝ) ((range u).image (fun k => 1/b^(k+1)))

theorem alphabet_card (b : ℝ) (u : ℕ) : (alphabet b u).card ≤ u+1 := by
  unfold alphabet
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ _)
  exact card_image_le.trans (card_range u).le

theorem place_lt {u : ℕ} (A : Finset ℕ) (i : Fin u) : kept A i < u := by
  have e := size_eq A i
  omega

theorem entry (b : ℝ) {u : ℕ} (A : Finset ℕ) (i : Fin u) :
    coeff b A i ∈ alphabet b u := by
  unfold coeff alphabet
  split
  · exact mem_insert_self _ _
  · exact mem_insert_of_mem (mem_image_of_mem _ (mem_range.mpr (place_lt A i)))

theorem nonzero_entry {b : ℝ} (hb : 1 < b) {u : ℕ} (A : Finset ℕ)
    (i : Fin u) (hi : (i:ℕ) ∉ A) : 1/b^u ≤ coeff b A i := by
  have p : 0 < b := by linarith
  rw [coeff,if_neg hi]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ hb.le (show kept A i + 1 ≤ u from place_lt A i))

theorem mask_minor (F : Finset (Finset ℕ)) (C : Finset ℕ) {b : ℝ} (hb : 1 < b)
    (u d : ℕ) (large : (u+1)^d < F.card)
    (distinct : ∀ A ∈ F, ∀ P ∈ F, A ≠ P → ∃ i < u,
      (i ∈ A ∧ i ∉ P) ∨ (i ∈ P ∧ i ∉ A)) :
    ∃ (x : Fin (d+1) → Finset ℕ) (v : Fin (d+1) → Fin u), (∀ i, x i ∈ F) ∧
      (1/b^u/2)^(d+1) ≤
        |(blockMatrix (fun A (i : Fin u) => coeff b A i) (fun i => coeff b C i) x v).det| := by
  have p : 0 < b := by linarith
  refine separated_minor F (alphabet b u) _ _ (by positivity) (fun A _ i => entry b A i)
    ?_ _ ?_
  · intro A ha P hp ne
    obtain ⟨j,hj,a|c⟩ := distinct A ha P hp ne
    · let i : Fin u := ⟨j,hj⟩
      refine ⟨i,?_⟩
      have z : coeff b A i = 0 := if_pos a.1
      rw [z,zero_sub,abs_neg]
      exact (nonzero_entry hb P i a.2).trans (le_abs_self _)
    · let i : Fin u := ⟨j,hj⟩
      refine ⟨i,?_⟩
      have z : coeff b P i = 0 := if_pos c.1
      rw [z,sub_zero]
      exact (nonzero_entry hb A i c.2).trans (le_abs_self _)
  · intro k hk
    have t := Nat.pow_le_pow_left (alphabet_card b u) k
    exact lt_of_le_of_lt (t.trans (Nat.pow_le_pow_right (by omega) (by omega))) large

end Erase251
#print axioms Erase251.alphabet_card
#print axioms Erase251.mask_minor
