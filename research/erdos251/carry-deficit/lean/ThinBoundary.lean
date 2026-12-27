import CommonWindow
import GapBudget

/-!
The cost of the initial exception is measured using the true
ordered pair count. The bound allows arbitrary concentration of
an individual gap among the exceptional indices.
-/
noncomputable section
namespace Carry251
open Finset
open Classical

def early (r i : ℕ) : ℕ := if i<r+4096 then 1 else 0
def errorRate : ℕ := 5000000000000

variable {Q a r : ℕ}

theorem early_total (Q r : ℕ) : (∑ i ∈ row Q r, early r i) ≤ 4096 := by
  have u : ((row Q r).filter (fun i => i<r+4096)) ⊆ Ico r (r+4096) := by
    intro i h
    exact mem_Ico.mpr ⟨(mem_Ico.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
  have t := card_le_card u
  rw [card_filter,Nat.card_Ico,show r+4096-r=4096 by omega] at t
  exact t

theorem Window.boundary (w : Window Q r) (l : 3000000000000000 ≤ Q)
    (u : Q ≤ 16000000000000000) :
    errorRate*(∑ v ∈ twins Q r, early r v.1) ≤ 4096*(twins Q r).card := by
  rw [sum_twins,mul_sum]
  calc
    _ ≤ ∑ i ∈ row Q r, (twins Q r).card * early r i := by
      refine sum_le_sum (fun i _ => ?_)
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (w.weight l u _)
    _ = (twins Q r).card * (∑ i ∈ row Q r, early r i) := by rw [mul_sum]
    _ ≤ _ := by rw [mul_comm 4096]; exact Nat.mul_le_mul_left _ (early_total Q r)

theorem Level.point (s : Level Q r a) {i : ℕ} (p : i ∈ row Q r) :
    (errorRate:ℝ)*|((menu Q).card:ℝ)-2*(missing Q a i).card| ≤
      (menu Q).card + ((errorRate:ℝ)*early r i)*(menu Q).card := by
  have h : ((missing Q a i).card:ℝ) ≤ (menu Q).card := by
    exact_mod_cast card_filter_le _ _
  rw [abs_sub_comm]
  by_cases k : i<r+4096
  · rw [early,if_pos k,Nat.cast_one,mul_one]
    have t : |2*((missing Q a i).card:ℝ)-(menu Q).card| ≤ (menu Q).card := by
      rw [abs_le]
      constructor <;> linarith only [h,Nat.cast_nonneg (α:=ℝ) (missing Q a i).card]
    exact le_trans (mul_le_mul_of_nonneg_left t (Nat.cast_nonneg _))
      (le_add_of_nonneg_left (Nat.cast_nonneg _))
  · rw [early,if_neg k,Nat.cast_zero,mul_zero,zero_mul,add_zero]
    have e : (errorRate:ℝ) ≤ accuracy := by
      exact_mod_cast (by decide : errorRate ≤ accuracy)
    exact le_trans (mul_le_mul_of_nonneg_right e (abs_nonneg _)) (s i p (by omega))

end Carry251
#print axioms Carry251.early_total
#print axioms Carry251.Window.boundary
#print axioms Carry251.Level.point
