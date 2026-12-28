import ReturnCount

/-!
Equality in the separation count forces every available multiple
of the spacing to occur. This determines all maximizing lengths.
-/
noncomputable section
namespace Principal251
open Finset
open Classical

variable {q M : ℕ} {x r : ℝ}

theorem packed_equality (s : Finset ℕ) (a : ∀ i ∈ s, q ≤ i ∧ i ≤ M)
    (h : ∀ i ∈ s, ∀ j ∈ s, i < j → q ≤ j-i) (e : s.card*q=M)
    (k : ℕ) (p : 0 < k) (l : k ≤ s.card) : k*q ∈ s := by
  induction s using Finset.induction_on_max generalizing M with
  | empty => simp at l;omega
  | @insert m s mx ih =>
    have u := a m (mem_insert_self _ _)
    have v : m ∉ s := fun y => (mx m y).false
    have b (i : ℕ) (hi : i ∈ s) : q ≤ i ∧ i ≤ m-q := by
      have z := h i (mem_insert_of_mem hi) m (mem_insert_self _ _) (mx i hi)
      have t := mx i hi
      exact ⟨(a i (mem_insert_of_mem hi)).1,by omega⟩
    have d (i : ℕ) (hi : i ∈ s) (j : ℕ) (hj : j ∈ s) (w : i < j) :
        q ≤ j-i := h i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) w
    have c := Average251.packed s b d
    rw [card_insert_of_notMem v,add_mul,one_mul] at e
    rw [card_insert_of_notMem v] at l
    rcases l.eq_or_lt with y|y
    · rw [y,add_mul,one_mul,show s.card*q+q=m by omega]
      exact mem_insert_self _ _
    exact mem_insert_of_mem (ih b d (by omega) (by omega))

def SharpZero (x r : ℝ) (q : ℕ) : Prop :=
  (∀ M : ℕ, countZero x r M*q ≤ M) ∧
  ∀ M : ℕ, 0 < M → (countZero x r M*q=M ↔ M=q ∨ M=2*q)

def Isolated (x r : ℝ) (q : ℕ) : Prop :=
  ∀ b : ℕ, 0 < b → b < q → ¬inside (b*x) (2*r)

theorem Isolated.gaps (h : Isolated x r q)
    (i j : ℕ) (a : inside (i*x) r) (b : inside (j*x) r) (l : i < j) :
    q ≤ j-i := by
  obtain ⟨w,t⟩ := a
  obtain ⟨z,d⟩ := b
  by_contra! s
  apply h (j-i) (Nat.sub_pos_of_lt l) s
  refine ⟨z-w,?_⟩
  rw [Nat.cast_sub l.le,Int.cast_sub,abs_le]
  obtain ⟨u,v⟩ := abs_le.mp t
  obtain ⟨u',v'⟩ := abs_le.mp d
  constructor <;> linarith only [u,v,u',v']

end Principal251
#print axioms Principal251.packed_equality
#print axioms Principal251.Isolated.gaps
