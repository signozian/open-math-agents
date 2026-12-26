import ClosedNumerator

/-!
At a cut i, keep all labels beyond that cut. The value before the
cut is determined by the prior omissions, their number and the
ordinary prime tail. This file uses the one-based normalization.
-/
noncomputable section
namespace Zero251
open Remote251 Erase251 Finset

def front (A : Finset ℕ) (i : ℕ) : ℝ :=
  ((closed A i:ℝ) + T i) / 2^(kept A i)

def truncated (A : Finset ℕ) (i : ℕ) : ℝ :=
  (closed A i:ℝ) / 2^(kept A i)

theorem front_zero (A : Finset ℕ) : front A 0 = classicalTotal := by
  simp [front,closed,kept,T,pre,classicalTotal_eq]

theorem split_tail (A : Finset ℕ) (i : ℕ) :
    front A i = truncated A i + T i / 2^(kept A i) := by
  rw [front,truncated,add_div]

theorem terminal (A : Finset ℕ) (i : ℕ) :
    walk A (front A i) i = T i := by
  rw [expand_walk,front]
  field_simp
  ring

theorem regular {A : Finset ℕ} {i : ℕ} (h : i ∉ A) :
    front A (i+1) = front A i := by
  rw [front,front,closed,kept,if_neg h,if_neg h,orig,pow_succ]
  push_cast
  field_simp
  ring

theorem jumped {A : Finset ℕ} {i : ℕ} (h : i ∈ A) :
    front A (i+1) = front A i + G i / 2^(kept A i) := by
  rw [front,front,closed,kept,if_pos h,if_pos h,← progress]
  ring

theorem monotone (A : Finset ℕ) : Monotone (front A) := by
  apply monotone_nat_of_le_succ
  intro i
  by_cases h : i ∈ A
  · rw [jumped h]
    exact le_add_of_nonneg_right (div_nonneg (G_nonneg i) (by positivity))
  · exact (regular h).ge

theorem unchanged {A : Finset ℕ} {i j : ℕ}
    (le : i ≤ j) (clean : ∀ h, i ≤ h → h < j → h ∉ A) :
    front A j = front A i := by
  induction j,le using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    rw [regular (clean j hj (by omega)),ih (fun h l r => clean h l (by omega))]

theorem before {A C : Finset ℕ} {i : ℕ}
    (eq : ∀ j < i, j ∈ A ↔ j ∈ C) :
    front A i = front C i := by
  have aux (j : ℕ) (l : j ≤ i) : kept A j = kept C j ∧ closed A j = closed C j := by
    induction j with
    | zero => exact ⟨rfl,rfl⟩
    | succ j ih =>
      obtain ⟨a,b⟩ := ih (by omega)
      simp only [kept,closed,a,b,eq j l, and_self]
  obtain ⟨a,b⟩ := aux i le_rfl
  rw [front,front,a,b]

theorem tail_height (i : ℕ) :
    0 ≤ T i ∧ T i ≤ 100*((i:ℝ)+2)^2 := by
  have x := G_nonneg i
  have y := G_le_poly i
  have p' : (p i:ℝ) ≤ 17*((i:ℝ)+2)^2 := Prior.nth_prime_le i
  unfold G at x y
  constructor
  · exact (Nat.cast_nonneg _).trans (sub_nonneg.mp x)
  · nlinarith [Nat.cast_nonneg (α:=ℝ) i]

end Zero251
#print axioms Zero251.front_zero
#print axioms Zero251.terminal
#print axioms Zero251.jumped
#print axioms Zero251.before
#print axioms Zero251.tail_height
