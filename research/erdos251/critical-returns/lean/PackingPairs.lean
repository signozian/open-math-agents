import ShortTriple

/-!
The first positive time and the span of any triple suffice to
bound the number of hits. Erasing the last two times gives a
short induction that also covers an odd number of returns.
-/
noncomputable section
namespace Return251
open Finset Principal251
open Classical

variable {c : ℝ} {M : ℕ}

def Spans (s : Finset ℕ) (c : ℝ) : Prop :=
  ∀ i ∈ insert 0 s, ∀ j ∈ s, ∀ k ∈ s, i < j → j < k →
    2 < (↑(k-i:ℕ):ℝ)*c

theorem Spans.subset {s t : Finset ℕ} (a : Spans s c) (e : t ⊆ s) : Spans t c := by
  intro i h j l k r p u
  exact a i (insert_subset_insert 0 e h) j (e l) k (e r) p u

theorem pack_positive (s : Finset ℕ) (p : 0 < c)
    (u : ∀ i ∈ s, i ≤ M) (l : ∀ i ∈ s, 1 < (i:ℝ)*c)
    (b : Spans s c) (n : s.Nonempty) : (s.card:ℝ) < M*c := by
  induction s using Finset.strongInductionOn generalizing M with
  | _ s ih =>
    let k := s.max' n
    have hk : k ∈ s := max'_mem _ _
    have g := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (u k hk) : (k:ℝ) ≤ M) p.le
    let t := s.erase k
    have kt := card_erase_add_one hk
    change t.card+1=s.card at kt
    by_cases z : t.Nonempty
    · let j := t.max' z
      have hj : j ∈ t := max'_mem _ _
      have hjs := (mem_erase.mp hj).2
      have jk : j < k := lt_of_le_of_ne (le_max' s j hjs) (mem_erase.mp hj).1
      let a := t.erase j
      have aj := card_erase_add_one hj
      change a.card+1=t.card at aj
      have sub : a ⊂ s := ssubset_trans (erase_ssubset hj) (erase_ssubset hk)
      have f : a ⊆ s := sub.1
      have y : (insert 0 a).Nonempty := ⟨0,mem_insert_self _ _⟩
      let i := (insert 0 a).max' y
      have hi : i ∈ insert 0 a := max'_mem _ _
      have ij : i < j := by
        rcases mem_insert.mp hi with d|d
        · rw [d]
          by_contra! h
          have v := l j hjs
          rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,zero_mul] at v
          norm_num at v
        exact lt_of_le_of_ne (le_max' t i (mem_erase.mp d).2) (mem_erase.mp d).1
      have gain := b i (insert_subset_insert 0 f hi) j hjs k hk ij jk
      rw [Nat.cast_sub (ij.trans jk).le] at gain
      have small : (a.card:ℝ) ≤ i*c := by
        by_cases e : a.Nonempty
        · exact (ih a sub (fun v w => le_max' _ v (mem_insert_of_mem w))
            (fun v w => l v (f w)) (b.subset f) e).le
        have w : a=∅ := eq_empty_iff_forall_notMem.mpr fun v o => e ⟨v,o⟩
        rw [w,card_empty,Nat.cast_zero]
        positivity
      rw [← kt,← aj]
      push_cast
      linarith only [small,gain,g]
    have w : t=∅ := eq_empty_iff_forall_notMem.mpr fun v o => z ⟨v,o⟩
    rw [← kt,w,card_empty,Nat.zero_add,Nat.cast_one]
    exact (l k hk).trans_le g

end Return251
#print axioms Return251.Spans.subset
#print axioms Return251.pack_positive
