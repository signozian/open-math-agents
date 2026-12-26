import InsertionSpacing

/-!
Each accepted insertion uses a disjoint interval of w+1 slots. The
count holds for all integers in any finite sample, without a sieve.
-/
namespace Info251
open Finset

variable {x : ℕ → ℤ} {a b d H i j n w : ℕ} {u v : ℤ}

theorem Accepted.ranks (h : Accepted x a b d H i u)
    (k : Accepted x a b d H j v) (lt : u < v) : i ≤ j := by
  by_contra! c
  exact (h.1.2 j c).not_ge (lt.trans k.1.1).le

theorem separated_count {S : Finset ℤ} (f : ℤ → ℕ)
    (bnd : ∀ u ∈ S, f u < n)
    (sep : ∀ u ∈ S, ∀ v ∈ S, u < v → f u + w < f v) :
    S.card*(w+1) ≤ n+w := by
  let g (q : ℤ × ℕ) := f q.1 + q.2
  have a : (S ×ˢ range (w+1)).card ≤ (range (n+w)).card := by
    apply card_le_card_of_injOn g
    · rintro ⟨u,t⟩ h
      obtain ⟨hu,ht⟩ := mem_product.mp h
      have h₁ := bnd u hu
      have h₂ := mem_range.mp ht
      exact mem_range.mpr (show f u+t < n+w by omega)
    · rintro ⟨u,t⟩ hu ⟨v,r⟩ hv e
      obtain ⟨u₀,t₀⟩ := mem_product.mp hu
      obtain ⟨v₀,r₀⟩ := mem_product.mp hv
      have t₁ : t < w+1 := mem_range.mp t₀
      have r₁ : r < w+1 := mem_range.mp r₀
      change f u+t = f v+r at e
      rcases lt_trichotomy u v with l|l|l
      · have := sep u u₀ v v₀ l
        omega
      · subst v
        exact Prod.ext rfl (Nat.add_left_cancel e)
      · have := sep v v₀ u u₀ l
        omega
  simpa using a

theorem unsupported_count {S : Finset ℤ} (inc : StrictMono x) (hd : 0 < d)
    (tests : ∀ u ∈ S, ∃ i < n, Accepted x a b d H i u)
    (margin : w < a) (left : 4*d*H < 2^(a-w)) (right : 4*H < 2^b) :
    S.card*(w+1) ≤ n+w := by
  choose! f hf using tests
  refine separated_count f (fun u hu => (hf u hu).1) ?_
  intro u hu v hv l
  have p := (hf u hu).2
  have q := (hf v hv).2
  exact insertion_spacing inc hd p q (p.ranks q l) (fun _ => l) margin left right

end Info251
#print axioms Info251.separated_count
#print axioms Info251.unsupported_count
