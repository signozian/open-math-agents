import InfinitePrefix

/-!
If the two values have a common denominator, the two tails at
every cut lie on that same grid. A strictly positive final excess
gives a strictly positive excess at every cut in the prefix.
-/
noncomputable section
namespace Erase251
open Finset Remote251

def run (A : Finset ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => if i ∈ A then 0 else run A i+1

variable {x : ℝ} {A : Finset ℕ} {d N i : ℕ} {a b : ℤ}

theorem common_grid (hx : (d:ℝ)*x = (a:ℝ))
    (hs : (d:ℝ)*classicalTotal = (b:ℝ)) (A : Finset ℕ) (i : ℕ) :
    ∃ z : ℤ, (d:ℝ)*excess A x i = z := by
  refine ⟨(2:ℤ)^(kept A i)*a - d*closed A i - (2^i*b - d*pre i),?_⟩
  rw [excess,expand_walk,T,← classicalTotal_eq]
  push_cast
  rw [← hx,← hs]
  ring

theorem positive_before (h : T N < walk A x N) (le : i ≤ N) :
    0 < excess A x i := by
  induction le using Nat.decreasingInduction with
  | self => exact sub_pos.mpr h
  | of_succ j _ ih =>
    by_cases e : j ∈ A
    · rw [drop_step e] at ih
      linarith [G_nonneg j]
    · rw [keep_step e] at ih
      linarith

theorem one_cost (hd : 0 < d) (hx : (d:ℝ)*x = (a:ℝ))
    (hs : (d:ℝ)*classicalTotal = (b:ℝ)) (h : T N < walk A x N) (le : i ≤ N) :
    1 ≤ (d:ℝ)*excess A x i := by
  obtain ⟨z,e⟩ := common_grid hx hs A i
  have p : 0 < (d:ℝ)*excess A x i :=
    mul_pos (by exact_mod_cast hd) (positive_before h le)
  rw [e] at p ⊢
  have l : (0:ℤ) < z := by exact_mod_cast p
  exact_mod_cast (show (1:ℤ) ≤ z by omega)

theorem run_power (hd : 0 < d) (hx : (d:ℝ)*x = (a:ℝ))
    (hs : (d:ℝ)*classicalTotal = (b:ℝ)) (h : T N < walk A x N) (le : i ≤ N) :
    (2:ℝ)^(run A i) ≤ d*excess A x i := by
  induction i with
  | zero => rw [run,pow_zero]; exact one_cost hd hx hs h le
  | succ i ih =>
    by_cases e : i ∈ A
    · rw [run,if_pos e,pow_zero]
      exact one_cost hd hx hs h le
    · rw [run,if_neg e,keep_step e,pow_succ]
      linarith only [ih (by omega)]

theorem run_charge (hd : 0 < d) (hx : (d:ℝ)*x = (a:ℝ))
    (hs : (d:ℝ)*classicalTotal = (b:ℝ)) (h : T N < walk A x N) (le : i ≤ N) :
    (2:ℝ)^(run A i) ≤ 1 + d*charge A x i := by
  unfold charge
  split
  · linarith only [run_power hd hx hs h le]
  · rename_i z
    push Not at z
    have j : run A i = 0 := by
      cases i with
      | zero => rfl
      | succ i =>
        have e : i ∈ A := by simpa using z.2
        rw [run,if_pos e]
    simp [j]

end Erase251
#print axioms Erase251.common_grid
#print axioms Erase251.run_power
#print axioms Erase251.run_charge
