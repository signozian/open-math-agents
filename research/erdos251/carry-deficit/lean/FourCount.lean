import FourChoices

/-!
Count the covered multipliers by four injections. The tested
property can be any finite consequence of the real inequalities.
-/
noncomputable section
namespace Carry251
open Finset

theorem bound_preimage {T : ℕ} {S : Finset ℕ} (f : ℕ → ℕ)
    (inj : Function.Injective f) :
    ((Icc 1 T).filter (fun t => f t ∈ S)).card ≤ S.card := by
  apply card_le_card_of_injOn f
  · intro t h
    exact (mem_filter.mp h).2
  · exact inj.injOn

theorem four_count {a T : ℕ} {S : Finset ℕ}
    (test : ∀ t : ℕ, 1 ≤ t → t ≤ T →
        t ∈ S ∨ t+a ∈ S ∨ 2*t ∈ S ∨ 2*(t+a) ∈ S) : T ≤ 4*S.card := by
  let B (f : ℕ → ℕ) := (Icc 1 T).filter fun t => f t ∈ S
  let R := B id
  let U := B (fun t => t+a)
  let V := B (fun t => 2*t)
  let W := B (fun t => 2*(t+a))
  have g : Icc 1 T ⊆ (R ∪ U) ∪ (V ∪ W) := by
    intro t h
    obtain ⟨l,u⟩ := mem_Icc.mp h
    simp only [R,U,V,W,B,mem_union,mem_filter,h,true_and,id_eq]
    rcases test t l u with c|c|c|c
    · exact Or.inl (Or.inl c)
    · exact Or.inl (Or.inr c)
    · exact Or.inr (Or.inl c)
    · exact Or.inr (Or.inr c)
  have b : R.card ≤ S.card := bound_preimage id Function.injective_id
  have c : U.card ≤ S.card := bound_preimage (fun t => t+a) (by intro i j h; dsimp at h; omega)
  have d : V.card ≤ S.card := bound_preimage (fun t => 2*t) (by intro i j h; dsimp at h; omega)
  have e : W.card ≤ S.card := bound_preimage (fun t => 2*(t+a)) (by intro i j h; dsimp at h; omega)
  have z := (card_le_card g).trans (card_union_le _ _)
  rw [Nat.card_Icc] at z
  have r := card_union_le R U
  have s := card_union_le V W
  omega

theorem many_multipliers {a T : ℕ} (u : a ≤ T)
    {x : ℝ} (h : Away (a*x)) {S : Finset ℕ}
    (detect : ∀ k : ℕ, 1 ≤ k → k ≤ 4*T → Away (k*x) → k ∈ S) :
    T ≤ 4*S.card := by
  apply four_count (a:=a)
  intro t b l
  rcases four_multiples h t with z|z|z|z
  · exact Or.inl (detect t b (by omega) z)
  · exact Or.inr (Or.inl (detect (t+a) (by omega) (by omega) z))
  · exact Or.inr (Or.inr (Or.inl (detect (2*t) (by omega) (by omega) z)))
  · exact Or.inr (Or.inr (Or.inr (detect (2*(t+a)) (by omega) (by omega) z)))

end Carry251
#print axioms Carry251.bound_preimage
#print axioms Carry251.four_count
#print axioms Carry251.many_multipliers
