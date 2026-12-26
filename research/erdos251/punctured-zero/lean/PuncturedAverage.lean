import CenterColumn

/-!
Count all test acceptances by charging those occurring when the center
itself fails the sieve. A finite cycling argument suffices for the
independence step. No hypothesis about randomness of primes is used.
-/
namespace Info251
open Finset
open Classical

variable {α β : Type*}

theorem card_indicator (S : Finset α) (p : α → Prop) [DecidablePred p] :
    (S.filter p).card = ∑ x ∈ S, if p x then (1:ℕ) else 0 := by
  rw [sum_boole,Nat.cast_id]

theorem double_count (X : Finset α) (S : Finset β) (ok : α → β → Prop) :
    (∑ x ∈ X, (S.filter (ok x)).card) =
      ∑ s ∈ S, (X.filter (fun x => ok x s)).card := by
  simp only [card_indicator]
  exact sum_comm

theorem punctured_average (X : Finset α) (S : Finset β)
    (ok gone : α → β → Prop) (k C : ℕ)
    (charge : ∀ x ∈ X, (S.filter (ok x)).card ≤
      k*(S.filter (fun s => ok x s ∧ gone x s)).card)
    (outside : ∀ s ∈ S, (X.filter (fun x => ok x s ∧ gone x s)).card ≤ C) :
    (∑ s ∈ S, (X.filter (fun x => ok x s)).card) ≤ k*(S.card*C) := by
  rw [← double_count X S ok]
  apply le_trans (sum_le_sum charge)
  rw [← mul_sum]
  simp only [card_indicator] at outside ⊢
  rw [sum_comm]
  apply Nat.mul_le_mul_left
  simpa using (sum_le_sum outside)

theorem chosen_sieve (X : Finset α) {S : Finset β} (hs : S.Nonempty)
    (ok gone : α → β → Prop) (k C : ℕ)
    (charge : ∀ x ∈ X, (S.filter (ok x)).card ≤
      k*(S.filter (fun s => ok x s ∧ gone x s)).card)
    (outside : ∀ s ∈ S, (X.filter (fun x => ok x s ∧ gone x s)).card ≤ C) :
    ∃ s ∈ S, (X.filter (fun x => ok x s)).card ≤ k*C := by
  by_contra! large
  have b := punctured_average X S ok gone k C charge outside
  have a := sum_lt_sum_of_nonempty hs large
  simp only [sum_const,smul_eq_mul] at a
  rw [mul_left_comm] at b
  exact a.not_ge b

end Info251
#print axioms Info251.double_count
#print axioms Info251.punctured_average
#print axioms Info251.chosen_sieve
