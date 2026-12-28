import OneQuotient

/-!
A finite run carries two budgets. The first pays for a single
approximation. The accumulated sum of the digits plus their count
pays for the discrepancy. Runs can be certified in any grouping.
-/
noncomputable section
namespace Principal251
open Finset
open Classical

inductive Run (C D : ℕ) : Basis → Basis → ℕ → ℕ → ℕ → Prop
  | nil (U : Basis) (z : ℕ) : Run C D U U z z 0
  | digit {u v : Col} {z a : ℕ} (p : 1 ≤ a)
      (l : a+2 ≤ allowance C v.2)
      (s : z+(a+1)+17 ≤ allowance (4*D) v.2) :
      Run C D (u,v) (v,advance u v a) z (z+(a+1)) 1
  | join {U V W : Basis} {z s w i j : ℕ} (first : Run C D U V z s i)
      (second : Run C D V W s w j) : Run C D U W z w (i+j)

variable {C D z w i : ℕ} {U V : Basis}

theorem Run.covers (h : Run C D U V z w i) : Covers C U V := by
  induction h with
  | nil => exact Covers.refl _ _
  | digit p l _ => exact digit_covers p l
  | join _ _ a b => exact a.trans b

theorem Run.regular (h : Run C D U V z w i) (p : Regular U) : Regular V :=
  (h.covers p).1

theorem Run.back {x : ℝ} (h : Run C D U V z w i)
    (p : Regular U) (f : Straddle x V.1 V.2) : Straddle x U.1 U.2 :=
  ((h.covers p).2.2 x f).1

end Principal251
#print axioms Principal251.Run.covers
#print axioms Principal251.Run.regular
#print axioms Principal251.Run.back
