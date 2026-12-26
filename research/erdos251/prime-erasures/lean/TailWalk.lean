import Remote

/-!
A deleted prime leaves the prospective tail unchanged. Retaining a prime
doubles its difference from the original tail. A lower bound at the
final cut implies the corresponding bound at every preceding cut.
-/
noncomputable section
namespace Erase251
open Remote251 Finset

def walk (A : Finset ℕ) (x : ℝ) : ℕ → ℝ
  | 0 => x
  | i+1 => if i ∈ A then walk A x i else 2*walk A x i - p i

def excess (A : Finset ℕ) (x : ℝ) (i : ℕ) := walk A x i - T i

def Valid (A : Finset ℕ) (x : ℝ) (N : ℕ) :=
  A ⊆ range N ∧ T N ≤ walk A x N

theorem orig (i : ℕ) : T (i+1) = 2*T i - p i := by
  rw [T,T,pre,pow_succ]
  push_cast
  ring

theorem progress (i : ℕ) : T (i+1) - T i = G i := by
  rw [orig, G]
  ring

variable {A : Finset ℕ} {x : ℝ} {N i : ℕ}

theorem drop_step (h : i ∈ A) :
    excess A x (i+1) = excess A x i - G i := by
  simp only [excess, walk, if_pos h]
  linarith [progress i]

theorem keep_step (h : i ∉ A) :
    excess A x (i+1) = 2 * excess A x i := by
  simp only [excess, walk, if_neg h, orig]
  ring

theorem Valid.nonneg (v : Valid A x N) (le : i ≤ N) : 0 ≤ excess A x i := by
  induction le using Nat.decreasingInduction with
  | self => exact sub_nonneg.mpr v.2
  | of_succ i _ ih =>
    by_cases h : i ∈ A
    · rw [drop_step h] at ih
      linarith [G_nonneg i]
    · rw [keep_step h] at ih
      linarith

theorem Valid.ge_cost (v : Valid A x N) (h : i ∈ A) : G i ≤ excess A x i := by
  have l := v.nonneg (show i+1 ≤ N from mem_range.mp (v.1 h))
  rw [drop_step h] at l
  exact sub_nonneg.mp l

theorem Valid.positive (v : Valid A x N) (h : i ∈ A) : 0 < excess A x i :=
  (G_pos i).trans_le (v.ge_cost h)

theorem Valid.ge_gap (v : Valid A x N) (h : i ∈ A) :
    (g i:ℝ)/2 ≤ excess A x i := by
  have l := G_nonneg (i+1)
  rw [G_succ] at l
  linarith [v.ge_cost h]

theorem Valid.advance (v : Valid A x N) (hi : i < N) :
    walk A x i ≤ walk A x (i+1) := by
  by_cases h : i ∈ A
  · simp only [walk,if_pos h,le_refl]
  · have l := v.nonneg hi.le
    unfold excess at l
    simp only [walk,if_neg h]
    linarith [show 0 ≤ T i - p i from G_nonneg i]

theorem same_input {B : Finset ℕ} (h : ∀ j < i, j ∈ A ↔ j ∈ B) :
    excess A x i = excess B x i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    by_cases ha : i ∈ A
    · rw [drop_step ha,drop_step ((h i (Nat.lt_succ_self _)).mp ha),
          ih (fun j hj => h j (by omega))]
    · rw [keep_step ha,keep_step (mt (h i (Nat.lt_succ_self _)).mpr ha),
          ih (fun j hj => h j (by omega))]

theorem clean_run {j : ℕ} (h : ∀ k, i ≤ k → k < j → k ∉ A) (le : i ≤ j) :
    excess A x j = 2^(j-i) * excess A x i := by
  induction j, le using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    rw [keep_step (h j hj (by omega)),ih (fun k hki hkj => h k hki (by omega)),
        show j+1-i = j-i+1 by omega,pow_succ',mul_assoc]

end Erase251
#print axioms Erase251.Valid.nonneg
#print axioms Erase251.Valid.ge_gap
#print axioms Erase251.clean_run
