import PairPopulation

/-!
The product lower bound is uniform in the harmonic numerator supplied
by the signal. This gives a sufficient arithmetic input to the pair test.
-/
noncomputable section
namespace Peak251
open Finset Remote251 Erase251 Filter
open Classical

theorem row_sum {α β : Type*} [DecidableEq α] (X : Finset α)
    (F : Finset (α × β)) (r : ℕ)
    (h : ∀ x ∈ X, r ≤ (F.filter fun u => u.1 = x).card) :
    X.card*r ≤ F.card := by
  have b := sum_le_sum h
  rw [sum_const,smul_eq_mul,sum_card_fiberwise_eq_card_filter] at b
  exact b.trans (card_filter_le _ _)

theorem population_lower :
    ∀ᶠ e in atTop, ∀ l r, Supplies e l r → Signal e → l*r ≤ (hits e).card := by
  filter_upwards [eventually_gt_atTop 0,close_of_signal,quotient_near]
    with e p near bound l r data sig
  obtain ⟨K,ev,good⟩ := sig
  have a := data.1 (wanted e K) (wanted_odd p ev)
  refine (Nat.mul_le_mul_right r a).trans (row_sum _ _ _ ?_)
  intro A ha
  have g := (mem_filter.mp ha).2
  obtain ⟨Q,odd,eq⟩ :=
    (parity_lift e (closed A (4*e)) K).mp g.2.1
  have b := data.2 Q odd (bound _ _ _ eq (near K good) g.2.2)
  refine b.trans (card_le_card_of_injOn (fun B => (A,B)) ?_ ?_)
  · intro B hb
    exact mem_filter.mpr ⟨matching_hit ha hb eq good,rfl⟩
  · intro B _ C _ H
    exact congrArg Prod.snd H

theorem supplied_gap_test (s : ∀ᶠ e in atTop, Supplies e 1 1) :
    (type_of% @Erdos251.erdos_251) ↔ Gaps Witness := by
  apply pinned_pair
  filter_upwards [s,population_lower] with e data mass sig
  exact hits_pos.mp (mass 1 1 data sig)

end Peak251
#print axioms Peak251.row_sum
#print axioms Peak251.population_lower
#print axioms Peak251.supplied_gap_test
