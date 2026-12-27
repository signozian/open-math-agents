import ClippedPrice
import AverageHeight

/-!
Arbitrary separated centers support a linear bound on the stronger
mass. Above a cost threshold the original mass is exponentially small.
-/
noncomputable section
namespace Average251
open Finset Remote251 Erase251 Zero251 Limit251
open Classical

def Fits (n : ℕ) (F : Finset (Finset ℕ)) (C : Finset ℝ) : Prop :=
  ∀ A ∈ F, A ⊆ range n ∧ covered n C A

variable {n : ℕ} {F : Finset (Finset ℕ)} {C : Finset ℝ} {D P : ℝ}

theorem boost_total (h : 32 ≤ n) (p : 0 < D)
    (sep : apart C D) (inside : Fits n F C) :
    ∑ A ∈ F, mass (refSum n) A ≤ 1 + 1600*D := by
  have b := prefix_pos h (le_refl n)
  have s : F ⊆ (range n).powerset := fun A a => mem_powerset.mpr (inside A a).1
  apply (cover_weight (f:=mass (refSum n)) (finite_half h) s
    (fun A a => (mass_pos b (mem_powerset.mp a)).le) inside).trans
  have z := start_total (prefix_pos h (Nat.zero_le _)) p sep ∅
  have q : base (refSum n) 0 ≤ 400 := by
    exact (prefix_high n 0).trans (by norm_num)
  apply le_trans _ (z.trans (by
    simp only [kept,pow_zero,div_one]
    linarith only [mul_le_mul_of_nonneg_left q p.le]))
  apply sum_le_sum
  intro c _
  simpa only [charge,share,offset,walk] using whole b (c+radius n/4)

theorem cost_total (h : 32 ≤ n) (p : 0 < D)
    (sep : apart C D) (inside : Fits n F C)
    (above : ∀ A ∈ F, P ≤ cost (refSum n) A) :
    Real.exp P * (∑ A ∈ F, weight (refSum n) A) ≤ 1+1600*D := by
  apply le_trans _ (boost_total h p sep inside)
  rw [mul_sum]
  apply sum_le_sum
  intro A a
  have b := prefix_pos h (le_refl n)
  have s := (inside A a).1
  exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (above A a))
    (weight_pos b s).le).trans (cost_gain b s)

theorem linear_total (h : 32 ≤ n) (p : 0 < D)
    (sep : apart C D) (inside : Fits n F C) :
    (∑ A ∈ F, weight (refSum n) A) ≤ 1+1600*D := by
  apply le_trans _ (boost_total h p sep inside)
  exact sum_le_sum fun A a => weight_le (prefix_pos h le_rfl) (inside A a).1

end Average251
#print axioms Average251.boost_total
#print axioms Average251.cost_total
#print axioms Average251.linear_total
