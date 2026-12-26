import RunDecode
import RunCharge

/-!
An explicit finite bound for the sum of the message entries, with
a small-gap term computed on the full, unedited list.
-/
noncomputable section
namespace Erase251
open Remote251 Finset

def rare (B : ℝ) (b i : ℕ) := lowCost B b (g i/2)

def budget (N m b : ℕ) (B U : ℝ) :=
  m*(2*(b:ℝ)+1) + 2*∑ i ∈ range N, (rare B b i:ℝ) + 4*U/((2:ℝ)^b*B)

variable {A : Finset ℕ} {N m i : ℕ} {B U x : ℝ}

theorem Valid.token_cost (v : Valid A x N) (hb : 0 < B) (b : ℕ) (hi : i ∈ A) :
    (token A x B i:ℝ) ≤ 2*b+1+2*(rare B b i:ℝ) + 2*charge A x i/((2:ℝ)^b*B) := by
  unfold token charge
  split
  · have hp : 0 < (g i:ℝ)/2 := by have := g_pos i; positivity
    have h : (lowCost B b (excess A x i):ℝ) ≤ (rare B b i:ℝ) :=
      Nat.cast_le.mpr (low_mono b hb hp (v.ge_gap hi))
    linarith [signed_price b hb (v.positive hi)]
  · rw [Nat.cast_zero]
    positivity

theorem Valid.message_cost (v : Valid A x N) (card : A.card = m)
    (hb : 0 < B) (b : ℕ) (upper : walk A x N ≤ U) :
    ((∑ k ∈ range m, message A x B k : ℕ):ℝ) ≤ budget N m b B U := by
  rw [total_message card,Nat.cast_sum]
  have h := sum_le_sum (s := A) (fun _ hi => v.token_cost hb b hi)
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,card,
    ← mul_sum,← sum_div,← mul_sum] at h
  have small : ∑ i ∈ A, (rare B b i:ℝ) ≤ ∑ i ∈ range N, (rare B b i:ℝ) :=
    sum_le_sum_of_subset_of_nonneg v.1 (fun i _ _ => Nat.cast_nonneg _)
  refine h.trans (add_le_add ?_ ?_)
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left small (by norm_num))
  · exact div_le_div_of_nonneg_right (by linarith [v.charge_le]) (by positivity)

end Erase251
#print axioms Erase251.Valid.token_cost
#print axioms Erase251.Valid.message_cost
