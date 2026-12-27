import AnchorAgreement22

/-!
A whole interval of scales avoids every one of the small rational
approximants. A chain meeting all late intervals would be constant.
-/
noncomputable section
namespace Interval251
open Finset Remote251 Erase251 Zero251 Limit251 Average251
open Classical

def good (x : ℝ) (t : ℕ) : Prop :=
  ∀ b : ℕ, ∀ y : ℝ, ¬ ClosePoint x t b y

variable {x y : ℝ} {t b : ℕ}

theorem ClosePoint.shrink (a : ClosePoint x t b y) :
    (t:ℝ) * |x-y| ≤ 1 := by
  have w : t ≤ 2^(441*t) :=
    (Nat.lt_two_pow_self (n:=t)).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have l : (t:ℝ) ≤ 2^(441*t)*b := by
    exact_mod_cast w.trans (Nat.le_mul_of_pos_right _ a.pos)
  exact (mul_le_mul_of_nonneg_right l (abs_nonneg _)).trans a.err

theorem ClosePoint.different (a : ClosePoint x t b y) (h : Irrational x) : x ≠ y := by
  obtain ⟨z,hz⟩ := a.rat
  intro e
  have p := Nat.mul_pos (by positivity : 0 < 2^(251*t)) a.pos
  rw [← e] at hz
  exact (h.natCast_mul p.ne').ne_int z hz

theorem good_run (h : Irrational x) (N : ℕ) :
    ∃ J ≥ N, ∀ t ≥ J, 3*t ≤ 4*J → good x t := by
  by_contra! no
  have get (m : ℕ) :
      ∃ t : ℕ, N+20+m ≤ t ∧ 3*t ≤ 4*(N+20+m) ∧
        ∃ b y, ClosePoint x t b y := by
    obtain ⟨t,a,b,c⟩ := no (N+20+m) (by omega)
    unfold good at c
    push Not at c
    exact ⟨t,a,b,c⟩
  choose t ht hu b y q using get
  have same (m : ℕ) : y m = y 0 := by
    induction m with
    | zero => rfl
    | succ m ih =>
      have a := ht m
      have d := hu m
      have e := ht (m+1)
      have f := hu (m+1)
      exact ((q (m+1)).agree (q m) (by omega) (by omega) (by omega)).trans ih
  have p := abs_pos.mpr (sub_ne_zero.mpr ((q 0).different h))
  obtain ⟨m,w⟩ := exists_nat_gt (1/|x-y 0|)
  have l : (m:ℝ) ≤ t m := by exact_mod_cast (show m ≤ t m by have := ht m;omega)
  have a := (q m).shrink
  rw [same m] at a
  exact ((div_lt_iff₀ p).mp w).not_ge ((mul_le_mul_of_nonneg_right l p.le).trans a)

end Interval251
#print axioms Interval251.ClosePoint.shrink
#print axioms Interval251.ClosePoint.different
#print axioms Interval251.good_run
