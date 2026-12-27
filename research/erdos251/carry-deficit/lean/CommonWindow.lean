import AnchorStep

/-!
A precise balance holds on every rank except for a short initial
part of a common interval. The interval is selected before the
base multiplier is chosen.
-/
noncomputable section
namespace Carry251
open Remote251 Collision251 Finset

set_option exponentiation.threshold 8192
set_option maxRecDepth 8192

theorem combine_errors {x y E : ℝ} (l : 1 ≤ ((2^2304:ℕ):ℝ)*x)
    (u : 8*E*x ≤ 1) (w : 0 ≤ y) (s : 8*E*y ≤ 1) :
    1 ≤ ((2^2304:ℕ):ℝ)*(x+y) ∧ 4*E*(x+y) ≤ 1 := by
  refine ⟨l.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right w)
    (Nat.cast_nonneg _)),?_⟩
  linarith only [u,s]

theorem travel_half {Q a i h : ℕ} (b : i+1 ≤ 16*Q) (l : 4096+h ≤ Q)
    (p : 0 < a) (v : a ≤ 2^1000)
    (x : Protected (T (i+1+h)) multiplier upperInteger (2^1120) 2304) :
    HalfStep (slope Q a i) (4*2^Q) accuracy := by
  have t := anchor_scale (le_trans (Nat.le_add_right _ _) l) p v
  have u := transfer_error t (le_trans (Nat.le_add_left _ _) l) b
  have y := combine_errors (protected_lower x p) (protected_upper x v)
    (mul_nonneg (Nat.cast_nonneg _) (positive_error Q a i)) u
  rw [← travel] at y
  exact half_step (Nat.cast_nonneg _) y.1 y.2 (shift_cost l)

def Level (Q r a : ℕ) :=
  ∀ i ∈ row Q r, r+4096 ≤ i →
    (accuracy:ℝ)*|2*((missing Q a i).card:ℝ)-(menu Q).card| ≤ (menu Q).card

theorem location {Q j i : ℕ} (q : Q ≤ j) (s : j ≤ 16*Q)
    (h : i ∈ row Q (j-Q)) (e : j-Q+4096 ≤ i) :
    i+1 ≤ 16*Q ∧ ∃ v : ℕ, j=i+1+v ∧ 4096+v ≤ Q := by
  have := mem_Ico.mp h
  exact ⟨by omega,j-(i+1),by omega,by omega⟩

theorem common_window (Q : ℕ) (l : 3000000000000000 ≤ Q)
    (u : Q ≤ 16000000000000000) :
    ∃ r : ℕ, Window Q r ∧ ∀ a : ℕ, 0 < a → a ≤ 2^1000 → Level Q r a := by
  obtain ⟨j,s,h⟩ := protected_word
  have b := s.rank
  have q : Q ≤ j := by omega
  have k : j ≤ 16*Q := by omega
  refine ⟨j-Q,⟨by omega⟩,?_⟩
  intro a p w i f e
  obtain ⟨g,v,x,t⟩ := location q k f e
  rw [x] at h
  exact (travel_half g t p w h).balance (Nat.cast_nonneg _)

end Carry251
#print axioms Carry251.combine_errors
#print axioms Carry251.travel_half
#print axioms Carry251.location
#print axioms Carry251.common_window
