import StripWitness

/-!
Disjoint certified intervals exclude all masks simultaneously.
Every mask that reaches zero must spend one omission on each strip.
-/
namespace Zero251
open Finset Remote251

theorem unused_strip (A : Finset ℕ) {m l : ℕ} (hm : 0 < m) (le : A.card < l) :
    ∃ j < l, ∀ i, j*m ≤ i → i < j*m+m → i ∉ A := by
  have h : ¬ range l ⊆ A.image (fun i => i/m) := by
    intro sub
    have z := (card_le_card sub).trans card_image_le
    rw [card_range] at z
    exact le.not_ge z
  obtain ⟨j,hj,no⟩ := not_subset.mp h
  refine ⟨j,mem_range.mp hj,?_⟩
  intro i lo hi mem
  have b := (Nat.le_div_iff_mul_le hm).mpr lo
  have s := (Nat.div_lt_iff_lt_mul hm).mpr (by rwa [Nat.succ_mul] : i < (j+1)*m)
  exact no (mem_image.mpr ⟨i,mem,by omega⟩)

theorem simultaneous {m l n P D : ℕ} (hm : 0 < m) (hn : l*m ≤ n) (hp : p (2*n-1) ≤ P)
    (blocks : ∀ j < l, Strip (j*m) m P D) {d : ℕ} (hd : 0 < d) (le : d ≤ D)
    (A : Finset ℕ) (ha : A.card < l) : ¬Hit n d A := by
  obtain ⟨j,hj,clean⟩ := unused_strip A hm ha
  have h := (Nat.mul_le_mul_right m (show j+1 ≤ l from hj)).trans hn
  rw [Nat.succ_mul] at h
  exact strip_excludes (blocks j hj) hd le hp h clean

theorem no_hits {m l n P D : ℕ} (hm : 0 < m) (hn : l*m ≤ n) (hp : p (2*n-1) ≤ P)
    (blocks : ∀ j < l, Strip (j*m) m P D) {d k : ℕ} (hd : 0 < d) (le : d ≤ D)
    (hk : k < l) : count p n k d = 0 := by
  rw [count_eq p n k d (fun _ _ => rfl),card_eq_zero]
  apply eq_empty_of_forall_notMem
  intro A ha
  obtain ⟨⟨_,size⟩,_,hit⟩ := mem_sample.mp ha
  exact simultaneous hm hn hp blocks hd le A (size.trans_lt hk) hit

end Zero251
#print axioms Zero251.unused_strip
#print axioms Zero251.simultaneous
#print axioms Zero251.no_hits
