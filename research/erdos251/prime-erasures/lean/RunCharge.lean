import TailWalk

/-!
An omission run is paid for by the preceding retained prime. The
first one may start at zero. The total is at most twice the edited
tail at the end of the mask.
-/
noncomputable section
namespace Erase251
open Remote251 Finset

def charge (A : Finset ℕ) (x : ℝ) (i : ℕ) :=
  if i = 0 ∨ i-1 ∉ A then excess A x i else 0

variable {A : Finset ℕ} {x : ℝ} {N i : ℕ}

theorem Valid.charge_pos (v : Valid A x N) (le : i ≤ N) :
    0 ≤ charge A x i := by
  unfold charge
  split
  · exact v.nonneg le
  · exact le_rfl

theorem charge_step (A : Finset ℕ) (x : ℝ) (i : ℕ) :
    charge A x (i+1) ≤ 2*(walk A x (i+1)-walk A x i) := by
  by_cases h : i ∈ A
  · simp [charge, h, walk]
  · have k : i+1 = 0 ∨ i+1-1 ∉ A := Or.inr (by simpa using h)
    rw [charge,if_pos k, keep_step h,walk,if_neg h,excess]
    linarith [show 0 ≤ T i - p i from G_nonneg i]

theorem Valid.terminal (v : Valid A x N) : 0 ≤ walk A x N :=
  (show 0 ≤ T N from (Nat.cast_nonneg _).trans (sub_nonneg.mp (G_nonneg N))).trans v.2

theorem Valid.charge_le (v : Valid A x N) :
    (∑ i ∈ A, charge A x i) ≤ 2*walk A x N := by
  have early : 0 ≤ T 0 := (Nat.cast_nonneg _).trans (sub_nonneg.mp (G_nonneg 0))
  have hx : 0 ≤ x - T 0 := v.nonneg (Nat.zero_le N)
  have h := sum_le_sum (s := range N) (fun i _ => charge_step A x i)
  rw [← mul_sum,sum_range_sub,walk] at h
  have sub : A ⊆ range (N+1) := v.1.trans (range_subset_range.mpr (by omega))
  refine (sum_le_sum_of_subset_of_nonneg sub (fun i hi _ =>
    v.charge_pos (Nat.le_of_lt_succ (mem_range.mp hi)))).trans ?_
  rw [sum_range_succ']
  have z : charge A x 0 = x - T 0 := by simp [charge,excess,walk]
  rw [z]
  linarith

end Erase251
#print axioms Erase251.Valid.charge_le
