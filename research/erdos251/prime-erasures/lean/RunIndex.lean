import Mathlib.Tactic

/-!
Identify omissions by their number in the ordered list of omissions.
At a first disagreement there is a later omission of the other mask
with the same number. The intervening labels have all been retained.
-/
namespace Erase251
open Finset

def order (A : Finset ℕ) (i : ℕ) := (A.filter (· < i)).card

variable {A C : Finset ℕ} {i j : ℕ}

theorem order_lt (hi : i ∈ A) : order A i < A.card :=
  card_lt_card (filter_ssubset.mpr ⟨i,hi,by simp⟩)

theorem order_strict (hi : i ∈ A) (lt : i < j) : order A i < order A j := by
  apply card_lt_card
  refine ⟨?_,?_⟩
  · intro k hk
    obtain ⟨a,b⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨a,lt_trans b lt⟩
  · intro sub
    have f := sub (mem_filter.mpr ⟨hi,lt⟩)
    exact lt_irrefl i (mem_filter.mp f).2

theorem order_inj (hi : i ∈ A) (hj : j ∈ A) (h : order A i = order A j) : i = j := by
  rcases lt_trichotomy i j with l|l|l
  · exact ((order_strict hi l).ne h).elim
  · exact l
  · exact ((order_strict hj l).ne h.symm).elim

theorem next_drop (eq : A.card = C.card) (hi : i ∈ A) (hc : i ∉ C)
    (h : ∀ k < i, k ∈ A ↔ k ∈ C) :
    ∃ j ∈ C, i < j ∧ order A i = order C j ∧
      (∀ k, i ≤ k → k < j → k ∉ C) := by
  have pref : C.filter (· < i) = A.filter (· < i) := by
    ext k
    simp only [mem_filter]
    exact and_congr_left (fun hk => (h k hk).symm)
  have lt : (C.filter (· < i)).card < C.card := by
    rw [pref,← eq]
    exact order_lt hi
  let F := C.filter (i ≤ ·)
  have ne : F.Nonempty := by
    by_contra no
    have e : C.filter (· < i) = C := by
      ext k
      simp only [mem_filter]
      exact ⟨And.left,fun hk => ⟨hk,lt_of_not_ge fun a =>
        no ⟨k,mem_filter.mpr ⟨hk,a⟩⟩⟩⟩
    exact lt.ne (congrArg card e)
  let j := F.min' ne
  obtain ⟨hj,l⟩ := mem_filter.mp (F.min'_mem ne)
  have ij : i < j := lt_of_le_of_ne l (fun e => hc (e.symm ▸ hj))
  have clean (k : ℕ) (b : i ≤ k) (d : k < j) (x : k ∈ C) : False :=
    d.not_ge (F.min'_le k (mem_filter.mpr ⟨x,b⟩))
  refine ⟨j,hj,ij,?_,clean⟩
  have e : C.filter (· < j) = C.filter (· < i) := by
    ext k
    simp only [mem_filter]
    exact ⟨fun a => ⟨a.1,lt_of_not_ge (fun b => clean k b a.2 a.1)⟩,
      fun a => ⟨a.1,lt_trans a.2 ij⟩⟩
  unfold order
  rw [e,pref]

theorem first_difference (ne : A ≠ C) :
    ∃ i, (∀ j < i, j ∈ A ↔ j ∈ C) ∧ ((i ∈ A ∧ i ∉ C) ∨ (i ∈ C ∧ i ∉ A)) := by
  have n : ∃ i, ¬(i ∈ A ↔ i ∈ C) := by
    by_contra! h
    exact ne (Finset.ext h)
  refine ⟨Nat.find n,?_,?_⟩
  · intro j hj
    exact not_not.mp (Nat.find_min n hj)
  · have h := Nat.find_spec n
    tauto

end Erase251
#print axioms Erase251.order_inj
#print axioms Erase251.next_drop
#print axioms Erase251.first_difference
