import LeastCenter

/-!
The odd part of a reduced denominator survives every prefix.
Clearing the smaller denominator at two equal markers identifies
the two odd parts even when the keep counts differ.
-/
noncomputable section
namespace Average251
open Finset Remote251 Erase251 Zero251 Limit251
open Classical

def twos (n : ℕ) (A : Finset ℕ) :=
  Classical.choose (Nat.exists_eq_two_pow_mul_odd (first_pos n A).ne')

def core (n : ℕ) (A : Finset ℕ) :=
  Classical.choose (Classical.choose_spec (Nat.exists_eq_two_pow_mul_odd (first_pos n A).ne'))

theorem core_spec (n : ℕ) (A : Finset ℕ) :
    Odd (core n A) ∧ first n A = 2^(twos n A) * core n A :=
  Classical.choose_spec (Classical.choose_spec
    (Nat.exists_eq_two_pow_mul_odd (first_pos n A).ne'))

theorem core_pos (n : ℕ) (A : Finset ℕ) : 0 < core n A := by
  obtain ⟨v,h⟩ := (core_spec n A).1
  omega

theorem core_le (n : ℕ) (A : Finset ℕ) : core n A ≤ first n A :=
  Nat.le_of_dvd (first_pos n A) (by rw [(core_spec n A).2];exact dvd_mul_left _ _)

def node (n : ℕ) (A : Finset ℕ) (i : ℕ) := walk A (aim n A) i

variable {n i j b : ℕ} {A E : Finset ℕ}

theorem clear_node_iff : clears b (node n A i) ↔
    clears (2^(kept A i) * b) (aim n A) := by
  rw [node,expand_walk]
  constructor
  · rintro ⟨a,e⟩
    refine ⟨a+b*closed A i,?_⟩
    push_cast
    linarith only [e]
  · rintro ⟨a,e⟩
    refine ⟨a-b*closed A i,?_⟩
    push_cast at e ⊢
    linarith only [e]

theorem node_first (n : ℕ) (A : Finset ℕ) (i : ℕ) :
    clears (first n A) (node n A i) :=
  clear_node_iff.mpr ((aim_cleared n A).scale (dvd_mul_left _ _))

theorem node_core (h : twos n A ≤ kept A i) :
    clears (core n A) (node n A i) := by
  apply clear_node_iff.mpr
  apply (aim_cleared n A).scale
  rw [(core_spec n A).2]
  exact mul_dvd_mul_right (pow_dvd_pow 2 h) _

theorem core_divides (v : clears b (node n A i)) : core n A ∣ b := by
  have a := least_clears (clear_node_iff.mp v)
  rw [(core_spec n A).2] at a
  have c := (Nat.coprime_two_right.mpr (core_spec n A).1).pow_right (kept A i)
  exact c.dvd_of_dvd_mul_left ((dvd_mul_left _ _).trans a)

theorem core_dvd_of_eq (v : node n A i = node n E j) : core n A ∣ core n E := by
  have a : clears (first n E) (node n A i) := by rw [v]; exact node_first _ _ _
  have b := core_divides a
  rw [(core_spec n E).2] at b
  exact ((Nat.coprime_two_right.mpr (core_spec n A).1).pow_right _).dvd_of_dvd_mul_left b

theorem same_core (v : node n A i = node n E j) : core n A = core n E :=
  Nat.dvd_antisymm (core_dvd_of_eq v) (core_dvd_of_eq v.symm)

end Average251
#print axioms Average251.clear_node_iff
#print axioms Average251.node_core
#print axioms Average251.core_divides
#print axioms Average251.same_core
