import Remote

/-!
Cumulative counts of a multiset of integer heights. The markers
record the successive increases in the optimum for a growing cap.
-/
noncomputable section
namespace Parity251
open Finset
open Classical

namespace Markers

def value (s : Multiset ℕ) (n : ℕ) := (s.filter (· ≤ n)).card

variable {s t : Multiset ℕ} {a b n v : ℕ}

theorem insert_in (s : Multiset ℕ) (u : a ≤ n) :
    value (a ::ₘ s) n=value s n + 1 := by
  unfold value
  rw [Multiset.filter_cons_of_pos (p:=fun x => x ≤ n) s u,Multiset.card_cons]

theorem insert_out (s : Multiset ℕ) (u : n < a) :
    value (a ::ₘ s) n=value s n := by
  unfold value
  rw [Multiset.filter_cons_of_neg (p:=fun x => x ≤ n) s u.not_ge]

theorem monotone (s : Multiset ℕ) : Monotone (value s) := by
  intro i j h
  unfold value
  have v := Multiset.filter_le (· ≤ i) (s.filter (· ≤ j))
  rw [Multiset.filter_filter] at v
  have f : (s.filter (fun x => x ≤ i ∧ x ≤ j)) = s.filter (· ≤ i) :=
    Multiset.filter_congr fun _ _ => ⟨And.left,fun p => ⟨p,p.trans h⟩⟩
  rw [f] at v
  exact Multiset.card_le_card v

theorem flat (h : b ≤ n) (p : ∀ x ∈ s, b < x → n < x) :
    value s n=value s b := by
  unfold value
  rw [Multiset.filter_congr (p:=fun x => x ≤ n) (q:=fun x => x ≤ b) (s:=s)
    (fun x m => by have := p x m; omega)]

def update (f : ℕ → ℕ) (a b n : ℕ) :=
  if a ≤ n then max (f n) (f (min n b)+1) else f n

theorem vacant (s : Multiset ℕ) (p : ∀ x ∈ s, x ≤ b) :
    value (a ::ₘ s) = update (value s) a b := by
  funext i
  unfold update
  split
  · rename_i h
    rw [insert_in _ h]
    rcases le_total i b with w|w
    · rw [min_eq_left w]
      omega
    · rw [min_eq_right w,flat w (fun x t u => (u.not_ge (p x t)).elim)]
      omega
  · exact insert_out s (by omega)

theorem replace (s : Multiset ℕ) (l : a ≤ b) (r : b < v)
    (p : ∀ x ∈ s, b < x → v ≤ x) :
    value (a ::ₘ s) = update (value (v ::ₘ s)) a b := by
  funext i
  unfold update
  split
  · rename_i h
    rw [insert_in _ h]
    rcases le_total i b with w|w
    · rw [min_eq_left w,insert_out _ (by omega : i<v)]
      omega
    · rw [min_eq_right w,insert_out _ r]
      rcases le_or_gt v i with g|g
      · rw [insert_in _ g]
        have := monotone s w
        omega
      · rw [insert_out _ g,flat w (fun x t u => g.trans_le (p x t u))]
        omega
  · rw [insert_out _ (by omega : i<a),insert_out _ (by omega : i<v)]

end Markers

end Parity251
#print axioms Parity251.Markers.insert_in
#print axioms Parity251.Markers.insert_out
#print axioms Parity251.Markers.monotone
#print axioms Parity251.Markers.flat
#print axioms Parity251.Markers.vacant
#print axioms Parity251.Markers.replace
