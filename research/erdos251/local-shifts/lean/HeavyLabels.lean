import FirstLabel

/-!
A suffix residue cap controls the total over all possible values of
the first omitted label. It therefore also controls the number of
labels with large multiplicity. The set of shifts is arbitrary.
-/
noncomputable section
namespace LocalShift251
open Finset

variable {M : Type} {k b C : ℕ} {X ε : ℝ}

def ResidueCap (S : Finset M) (num : M → ℤ) (k C : ℕ) : Prop :=
  ∀ V : Finset M, V ⊆ S →
    (∀ x ∈ V, ∀ y ∈ V, (2:ℤ)^k ∣ 2*(num x-num y)) → V.card ≤ C

theorem mass_bound (S : Finset M) (num : M → ℤ) (U : Finset ℕ)
    (F : Finset ℤ) (f : ℤ → Finset (M × ℕ)) (cap : ResidueCap S num k C)
    (a : 2*ε<1) (fit : ∀ p ∈ F, ∀ x ∈ f p,
      x.1 ∈ S ∧ x.2 ∈ U ∧ Test k b X ε (num x.1) p x.2) :
    ∑ p ∈ F, (f p).card ≤ C * U.card := by
  classical
  let V := S.filter fun m => ∃ p : ℤ, ∃ u : ℕ, Test k b X ε (num m) p u
  have v : V.card ≤ C := by
    apply cap _ (filter_subset _ _)
    intro x hx y hy
    obtain ⟨p,u,t⟩ := (mem_filter.mp hx).2
    obtain ⟨q,w,s⟩ := (mem_filter.mp hy).2
    exact t.residue s a
  have dis : (F:Set ℤ).PairwiseDisjoint f := by
    intro p hp q hq ne
    apply disjoint_left.mpr
    intro x h g
    exact ne ((fit _ hp _ h).2.2.recover (fit _ hq _ g).2.2 a)
  have sub : F.biUnion f ⊆ V ×ˢ U := by
    intro x s
    obtain ⟨p,hp,h⟩ := mem_biUnion.mp s
    obtain ⟨u,c,t⟩ := fit p hp x h
    exact mem_product.mpr ⟨mem_filter.mpr ⟨u,p,x.2,t⟩,c⟩
  rw [← card_biUnion dis]
  apply le_trans (card_le_card sub)
  rw [card_product]
  exact Nat.mul_le_mul_right _ v

theorem heavy_bound (S : Finset M) (num : M → ℤ) (U : Finset ℕ)
    (F : Finset ℤ) (f : ℤ → Finset (M × ℕ)) (cap : ResidueCap S num k C)
    (a : 2*ε<1) (fit : ∀ p ∈ F, ∀ x ∈ f p,
      x.1 ∈ S ∧ x.2 ∈ U ∧ Test k b X ε (num x.1) p x.2)
    {n : ℕ} (many : ∀ p ∈ F, n ≤ (f p).card) :
    F.card*n ≤ C * U.card := by
  have t := sum_le_sum many
  rw [sum_const,smul_eq_mul] at t
  exact t.trans (mass_bound S num U F f cap a fit)

end LocalShift251
#print axioms LocalShift251.mass_bound
#print axioms LocalShift251.heavy_bound
