import PuncturedAverage

/-!
Only the punctured data are read. Forcing the sieve coordinate of a
divisor of the center leaves every accepted observation unchanged.
-/
namespace Info251
open Finset
open Classical

variable {I α : Type*} [Fintype I] [DecidableEq I] {k : ℕ}

theorem pin_coordinate (i : I) (c : Fin k)
    (ok gone : (I → Fin k) → Prop)
    (stable : ∀ f, ok f → ok (Function.update f i c))
    (absent : ∀ f, f i = c → gone f) :
    (univ.filter ok).card ≤ k*(univ.filter (fun f => ok f ∧ gone f)).card := by
  let B := univ.filter (fun f => ok f ∧ gone f)
  let record (f : I → Fin k) := (f i, Function.update f i c)
  have l : (univ.filter ok).card ≤ ((univ : Finset (Fin k)) ×ˢ B).card := by
    apply card_le_card_of_injOn record
    · intro f h
      have a := (mem_filter.mp h).2
      exact mem_product.mpr ⟨mem_univ _,mem_filter.mpr
        ⟨mem_univ _,stable f a,absent _ (Function.update_self i c f)⟩⟩
    · intro f _ g _ eq
      have e : f i = g i := congrArg Prod.fst eq
      have z : Function.update f i c = Function.update g i c := congrArg Prod.snd eq
      funext j
      by_cases b : j = i
      · exact b.symm ▸ e
      · simpa [Function.update_of_ne b] using congrFun z j
  simpa only [card_product,card_univ,Fintype.card_fin] using l

theorem selected_screen (X : Finset α) (c : Fin k)
    (ok gone : α → (I → Fin k) → Prop)
    (C : ℕ)
    (pin : ∀ x ∈ X, ∃ i : I, (∀ f, ok x f → ok x (Function.update f i c)) ∧
      (∀ f, f i = c → gone x f))
    (outside : ∀ f, (X.filter (fun x => ok x f ∧ gone x f)).card ≤ C) :
    ∃ f, (X.filter (fun x => ok x f)).card ≤ k*C := by
  have support : (univ : Finset (I → Fin k)).Nonempty := ⟨fun _ => c,mem_univ _⟩
  have bound : ∀ x ∈ X, (univ.filter (ok x)).card ≤
      k*(univ.filter (fun f => ok x f ∧ gone x f)).card := by
    intro x hx
    obtain ⟨i,s,h⟩ := pin x hx
    exact pin_coordinate i c (ok x) (gone x) s h
  obtain ⟨f,_,l⟩ := chosen_sieve X support ok gone k C bound (fun f _ => outside f)
  exact ⟨f,l⟩

end Info251
#print axioms Info251.pin_coordinate
#print axioms Info251.selected_screen
