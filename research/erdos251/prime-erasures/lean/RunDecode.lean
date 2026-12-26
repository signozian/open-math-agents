import TailWalk
import RunTokens
import RunIndex

/-!
A fixed target and one integer symbol per omitted prime suffice.
The first symbols of two different runs cannot agree across a stretch
of unchanged primes that includes one skipped by the other path.
-/
noncomputable section
namespace Erase251
open Remote251 Finset

def token (A : Finset ℕ) (x B : ℝ) (i : ℕ) :=
  if i = 0 ∨ i-1 ∉ A then signed (band B (excess A x i)) else 0

def message (A : Finset ℕ) (x B : ℝ) (k : ℕ) : ℕ :=
  ∑ i ∈ A, if order A i = k then token A x B i else 0

variable {A C : Finset ℕ} {x B : ℝ} {N m i : ℕ}

theorem read_token (h : i ∈ A) : message A x B (order A i) = token A x B i := by
  unfold message
  rw [sum_eq_single_of_mem i h]
  · simp
  · intro j hj hji
    exact if_neg (fun e => hji (order_inj hj h e))

theorem total_message (h : A.card = m) :
    (∑ k ∈ range m, message A x B k) = ∑ i ∈ A, token A x B i := by
  unfold message
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  have h' : order A i < m := (order_lt hi).trans_eq h
  simp [h']

theorem diverge (v : Valid A x N) (hb : 0 < B) (eq : A.card = C.card)
    (hi : i ∈ A) (hc : i ∉ C) (h : ∀ k < i, k ∈ A ↔ k ∈ C) :
    message A x B (order A i) ≠ message C x B (order A i) := by
  obtain ⟨j,hj,ij,same,clean⟩ := next_drop eq hi hc h
  have start : j-1 ∉ C := clean (j-1) (by omega) (by omega)
  rw [read_token hi,same,read_token hj]
  have hx := v.positive hi
  have two : (2:ℝ) ≤ 2^(j-i) := by
    simpa using pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ)) (show 1 ≤ j-i by omega)
  have hy : 2*excess A x i ≤ excess C x j := by
    rw [clean_run clean ij.le,← same_input h]
    exact mul_le_mul_of_nonneg_right two hx.le
  unfold token
  rw [if_pos (Or.inr start)]
  split
  · exact separate hb hx hy
  · exact (signed_pos _).ne

theorem recover (v : Valid A x N) (u : Valid C x N) (hb : 0 < B)
    (a : A.card = m) (c : C.card = m)
    (same : ∀ k < m, message A x B k = message C x B k) : A = C := by
  by_contra ne
  obtain ⟨i,h,ac|ca⟩ := first_difference ne
  · exact diverge v hb (a.trans c.symm) ac.1 ac.2 h (same _ ((order_lt ac.1).trans_eq a))
  · exact diverge u hb (c.trans a.symm) ca.1 ca.2 (fun j hj => (h j hj).symm)
      (same _ ((order_lt ca.1).trans_eq c)).symm

end Erase251
#print axioms Erase251.total_message
#print axioms Erase251.recover
