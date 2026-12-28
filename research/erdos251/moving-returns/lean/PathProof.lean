import HeightPath

/-!
Every accepted panel proves its universal lower assertion.
In strict mode the same panel constructs a path of small values.
-/
noncomputable section
namespace Parity251
open Finset
open Classical

theorem sound {strict : Bool} {n h m l : ℕ} {data : List (ℕ × ℕ)}
    (f : verify strict m l n h data = true) : Route strict n h m l := by
  induction data generalizing n h with
  | nil =>
    rw [verify,decide_eq_true_eq] at f
    obtain ⟨rfl,rfl⟩ := f
    exact Route.nil _ _
  | cons p rest ih =>
    obtain ⟨b,d⟩ := p
    rw [verify] at f
    split at f
    · split at f
      · rw [Bool.and_eq_true,Bool.not_eq_true'] at f
        exact (Route.wait (strict:=strict)
          (fun e => (Bool.false_ne_true (f.1.symm.trans e)).elim)).join (ih f.2)
      · rw [Bool.and_eq_true,decide_eq_true_eq] at f
        exact (Route.wait (fun _ => upper_return f.1)).join (ih f.2)
    · rw [Bool.and_eq_true,decide_eq_true_eq] at f
      exact (Route.rise f.1).join (ih f.2)

end Parity251
#print axioms Parity251.sound
