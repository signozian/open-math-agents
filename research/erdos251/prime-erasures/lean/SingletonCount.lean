import TargetCount

/-!
If a collection is injective, each of its members with a second
representation requires a distinct outside member. The resulting
singleton bound refers to the full set of masks.
-/
namespace Erase251
open Finset

variable {α : Type*} [DecidableEq α]

def singles (F : Finset α) (f : α → ℕ) :=
  F.filter (fun a => ∀ b ∈ F, f b = f a → b = a)

theorem singleton_bound (F I : Finset α) (f : α → ℕ)
    (sub : I ⊆ F) (inj : Set.InjOn f I) :
    2 * I.card ≤ F.card + (singles F f).card := by
  classical
  have le : (I \ singles F f).image f ⊆ (F \ I).image f := by
    intro y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    obtain ⟨mem,fails⟩ := mem_sdiff.mp ha
    have no : ¬∀ b ∈ F, f b = f a → b = a :=
      fun yes => fails (mem_filter.mpr ⟨sub mem,yes⟩)
    push Not at no
    obtain ⟨b,hb,e,d⟩ := no
    exact mem_image.mpr ⟨b,mem_sdiff.mpr ⟨hb,fun c => d (inj c mem e)⟩,e⟩
  have small := (card_le_card le).trans card_image_le
  rw [card_image_iff.mpr (inj.mono (show (↑(I \ singles F f) : Set α) ⊆ I
    from fun _ h => (mem_sdiff.mp h).1))] at small
  have eq := card_sdiff_add_card_eq_card sub
  have ub := card_le_card_sdiff_add_card (s := I) (t := singles F f)
  omega

theorem unique_masks (N m : ℕ) (I : Finset (Finset ℕ))
    (sub : I ⊆ masks N m) (inj : Set.InjOn (fun A => closed A N) I) :
    2*I.card ≤ N.choose m + (singles (masks N m) (fun A => closed A N)).card := by
  rw [← masks_size]
  exact singleton_bound _ _ _ sub inj

end Erase251
#print axioms Erase251.singleton_bound
#print axioms Erase251.unique_masks
