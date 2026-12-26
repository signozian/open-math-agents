import Mathlib.Tactic

/-!
Encode each quotient by a run of zeros and a delimiter. Only the
positions of the delimiters and the remainders have to be kept.
-/
namespace Erase251
open Finset

def mark (L : ℕ) (f : ℕ → ℕ) (i : ℕ) :=
  i + ∑ j ∈ range (i+1), f j / L

def markers (m L : ℕ) (f : ℕ → ℕ) := (range m).image (mark L f)

variable {m L i : ℕ} {f g : ℕ → ℕ}

theorem mark_strict (L : ℕ) (f : ℕ → ℕ) : StrictMono (mark L f) := by
  apply strictMono_nat_of_lt_succ
  intro i
  unfold mark
  rw [sum_range_succ _ (i+1)]
  exact Nat.add_lt_add_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)

theorem marker_range (hl : 0 < L) (bd : ∑ i ∈ range m, f i ≤ m*L) :
    markers m L f ⊆ range (2*m) := by
  have bound : (∑ i ∈ range m, f i/L) ≤ m := by
    apply le_of_mul_le_mul_right _ hl
    rw [sum_mul]
    exact (sum_le_sum (fun i _ => Nat.div_mul_le_self (f i) L)).trans bd
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have lt := mem_range.mp hi
  have aux : ∑ j ∈ range (i+1), f j/L ≤ m :=
    (sum_le_sum_of_subset (range_subset_range.mpr lt)).trans bound
  rw [mem_range,mark]
  omega

theorem earlier_mark (_hi : i < m) (before : ∀ j < i, f j = g j)
    (lt : f i/L < g i/L) : mark L f i ∉ markers m L g := by
  have pref : ∑ k ∈ range i, f k/L = ∑ k ∈ range i, g k/L :=
    sum_congr rfl (fun k hk => by rw [before k (mem_range.mp hk)])
  have b : mark L f i < mark L g i := by
    unfold mark
    rw [sum_range_succ,sum_range_succ,pref]
    omega
  intro h
  obtain ⟨j,_,e⟩ := mem_image.mp h
  by_cases ji : j < i
  · have same : mark L g j = mark L f j := by
      unfold mark
      exact congrArg (j+·) (sum_congr rfl (fun k hk => by
        rw [before k (by have := mem_range.mp hk; omega)]))
    exact (mark_strict L f ji).ne (same.symm.trans e)
  · exact b.not_ge (((mark_strict L g).monotone (by omega : i ≤ j)).trans_eq e)

def residue (m : ℕ) (L : ℕ) (hl : 0 < L) (f : ℕ → ℕ) : Fin m → Fin L :=
  fun k => ⟨f k % L, Nat.mod_lt _ hl⟩

theorem unary_unique (hl : 0 < L) (same : markers m L f = markers m L g)
    (rem : residue m L hl f = residue m L hl g) :
    ∀ i < m, f i = g i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have before (j : ℕ) (h : j < i) : f j = g j := ih j h (h.trans hi)
    have eq : f i / L = g i / L := by
      rcases lt_trichotomy (f i/L) (g i/L) with a|a|a
      · have h : mark L f i ∈ markers m L f := mem_image_of_mem _ (mem_range.mpr hi)
        exact (earlier_mark hi before a (same ▸ h)).elim
      · exact a
      · have h : mark L g i ∈ markers m L g := mem_image_of_mem _ (mem_range.mpr hi)
        exact (earlier_mark hi (fun j hj => (before j hj).symm) a (same.symm ▸ h)).elim
    have r : f i%L = g i%L := congrArg Fin.val (congrFun rem ⟨i,hi⟩)
    calc
      f i = f i%L + L*(f i/L) := (Nat.mod_add_div _ _).symm
      _ = g i%L + L*(g i/L) := by rw [r,eq]
      _ = g i := Nat.mod_add_div _ _

end Erase251
#print axioms Erase251.marker_range
#print axioms Erase251.unary_unique
