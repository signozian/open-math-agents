import StabilityBudget

/-!
A finite stability bound for the actual unedited tails and an ordered
prime subsequence. The coefficient of the interruption count is one.
-/
noncomputable section
namespace Thin251
open Finset Remote251
namespace Schedule

theorem stability (s : Schedule) (N r : ℕ) (hr : r ≤ N) (δ : ℝ) (hd : 0 < δ)
    (S : Finset ℕ) (sub : S ⊆ range N)
    (away : ∀ i ∈ S, δ ≤ |s.tail i - T (s.index i)|) :
    (S.card:ℝ) ≤ r * (missed s.index (N+r):ℝ) + allowance N / (2^r*δ) := by
  let U := interrupted s.index N r
  let E := S \ U
  have small : E ⊆ range N := fun _ h => sub (sdiff_subset h)
  have cost (i : ℕ) (hi : i ∈ E) : 2^r*δ ≤ s.height (i+r) := by
    obtain ⟨hit,skip⟩ := mem_sdiff.mp hi
    have clean : missed s.index (i+r) = missed s.index i := by
      by_contra bad
      exact skip (mem_filter.mpr ⟨sub hit,bad⟩)
    exact (mul_le_mul_of_nonneg_left (away i hit)
      (by positivity : (0:ℝ) ≤ 2^r)).trans (s.near i r clean)
  have e := sum_le_sum cost
  rw [sum_const,nsmul_eq_mul] at e
  have incl : (∑ i ∈ E, s.height (i+r)) ≤ ∑ i ∈ range N, s.height (i+r) :=
    sum_le_sum_of_subset_of_nonneg small fun _ _ _ => s.nonneg _
  have upper : (E.card:ℝ) ≤ allowance N / (2^r*δ) := by
    apply (le_div_iff₀ (by positivity : (0:ℝ) < 2^r*δ)).mpr
    exact e.trans (incl.trans (s.sum_cost N r hr))
  have left : (S.card:ℝ) ≤ E.card + U.card := by
    exact_mod_cast (card_le_card_sdiff_add_card (s := S) (t := U))
  have right : (U.card:ℝ) ≤ r * (missed s.index (N+r):ℝ) := by
    exact_mod_cast interruption_bound s.rising N r
  linarith

def Away (s : Schedule) (d : ℕ) (δ : ℝ) (i : ℕ) :=
  ∀ z : ℤ, δ ≤ |s.tail i - z/(d:ℝ)|

theorem grid_stability (s : Schedule) (d : ℕ) (hd : 0 < d)
    (z : ℤ) (rat : (d:ℝ) * classicalTotal = z)
    (N r : ℕ) (hr : r ≤ N) (δ : ℝ) (ht : 0 < δ)
    (S : Finset ℕ) (sub : S ⊆ range N) (away : ∀ i ∈ S, s.Away d δ i) :
    (S.card:ℝ) ≤ r * (missed s.index (N+r):ℝ) + allowance N / (2^r*δ) := by
  apply s.stability N r hr δ ht S sub
  intro i hi
  let j := s.index i
  have e : T j = ((2^j*z-(d:ℤ)*pre j : ℤ):ℝ)/(d:ℝ) := by
    rw [T,← classicalTotal_eq]
    push_cast
    rw [← rat]
    field_simp [show (d:ℝ) ≠ 0 by positivity]
  rw [e]
  exact away i hi _

end Schedule
end Thin251
#print axioms Thin251.Schedule.stability
#print axioms Thin251.Schedule.grid_stability
