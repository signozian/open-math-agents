import Remote
import Mathlib.Tactic

/-!
Comparing two choices within a block. The suffix after the block has
the same output rank for both choices. The last gap has coefficient one.
-/
noncomputable section
namespace Thin251
open Finset Remote251

def skipAt (a : ℕ → ℕ) (d j : ℕ) := if d ≤ j then a (j+1) else a j

def block (a : ℕ → ℕ) (B t L d : ℕ) :=
  ∑ j ∈ range L, (skipAt a d j:ℝ) / (B:ℝ)^(t+j+1)

def fold (a : ℕ → ℕ) (B d f : ℕ) :=
  ∑ j ∈ Ico d f, (a (j+1)-a j)*B^(f-(j+1))

theorem change (a : ℕ → ℕ) (m : Monotone a) (B t L d f : ℕ)
    (base : 2 ≤ B) (order : d ≤ f) (room : f ≤ L) :
    block a B t L d - block a B t L f = (fold a B d f:ℝ)/(B:ℝ)^(t+f) := by
  let g (j : ℕ) := ((a (j+1)-a j:ℕ):ℝ) * (B:ℝ)^(f-(j+1)) / (B:ℝ)^(t+f)
  have e (j : ℕ) : (skipAt a d j:ℝ)/(B:ℝ)^(t+j+1) -
      (skipAt a f j:ℝ)/(B:ℝ)^(t+j+1) =
      if d ≤ j ∧ j < f then g j else 0 := by
    by_cases hd : d ≤ j
    · by_cases hf : f ≤ j
      · simp [skipAt,hd,hf,not_lt.mpr hf]
      · have hj : j < f := lt_of_not_ge hf
        simp only [skipAt,hd,hf,hj,and_self,if_true,if_false,g]
        rw [Nat.cast_sub (m (Nat.le_succ j)),← sub_div,
          show t+f=t+j+1+(f-(j+1)) by omega,pow_add _ (t+j+1),mul_div_mul_right]
        exact pow_ne_zero _ (by exact_mod_cast (by omega : B ≠ 0))
    · simp [skipAt,hd,show ¬ f ≤ j by omega]
  unfold block
  rw [← sum_sub_distrib]
  simp_rw [e]
  rw [← sum_filter]
  have s : (range L).filter (fun j => d ≤ j ∧ j < f) = Ico d f := by
    ext j
    simp only [mem_filter,mem_range,mem_Ico]
    omega
  rw [s,fold,Nat.cast_sum,sum_div]
  exact sum_congr rfl (fun j _ => by rw [Nat.cast_mul,Nat.cast_pow])

theorem final_gap (a : ℕ → ℕ) (B d f : ℕ) (h : d ≤ f) :
    fold a B d (f+1) = B*fold a B d f + (a (f+1)-a f) := by
  unfold fold
  rw [sum_Ico_succ_top h,Nat.sub_self,pow_zero,mul_one,mul_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  have := (mem_Ico.mp hi).2
  rw [show f+1-(i+1) = f-(i+1)+1 by omega,pow_succ]
  ring

theorem adjacent (n B t L d : ℕ) (base : 2 ≤ B) (room : d+1 ≤ L) :
    block (fun i => p (n+i)) B t L d - block (fun i => p (n+i)) B t L (d+1) =
      (g (n+d):ℝ)/(B:ℝ)^(t+(d+1)) := by
  rw [change _ (fun _ _ hi => p_strictMono.monotone (Nat.add_le_add_left hi n))
    B t L d _ base (by omega) room,final_gap _ _ _ _ le_rfl]
  simp [fold,g,Nat.add_assoc]

end Thin251
#print axioms Thin251.change
#print axioms Thin251.final_gap
#print axioms Thin251.adjacent
