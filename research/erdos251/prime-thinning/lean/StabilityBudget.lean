import MatchedTails
import LabelGrowth

/-!
A nonasymptotic budget for the sum of the displaced terminal heights.
The logarithmic estimate only needs elementary prime growth.
-/
noncomputable section
namespace Thin251
open Finset Filter Remote251

def allowance (N : ℕ) :=
  336*((N:ℝ)+2)*Real.log ((N:ℝ)+2)+Schedule.cover (3*N)/2^N

theorem Schedule.tail_mono (s : Schedule) : Monotone s.tail :=
  monotone_nat_of_le_succ fun n => sub_nonneg.mp (s.jump n ▸ s.nonneg n)

theorem Schedule.later (s : Schedule) (n l : ℕ) :
    s.tail n ≤ s.label (n+l) + s.tail (n+l)/2^l := by
  induction l generalizing n with
  | zero => simp
  | succ l ih =>
    have h := ih (n+1)
    have e : n+1+l = n+(l+1) := by omega
    rw [e,s.advance] at h
    have inc : (s.label n:ℝ) ≤ s.label (n+(l+1)) := by
      exact_mod_cast Remote251.p_strictMono.monotone (s.rising.monotone (by omega :
        n ≤ n+(l+1)))
    rw [pow_succ,← div_div]
    linarith only [h,inc]

theorem Schedule.sum_cost (s : Schedule) (N r : ℕ) (hr : r ≤ N) :
    (∑ i ∈ range N, s.height (i+r)) ≤ allowance N := by
  have h (i : ℕ) : s.height (i+r) = s.tail ((i+1)+r) - s.tail (i+r) := by
    rw [s.jump,show i+r+1=i+1+r by omega]
  simp_rw [h]
  rw [sum_range_sub (fun i => s.tail (i+r)),Nat.zero_add]
  have up := s.later (2*N) N
  rw [show 2*N+N=3*N by omega] at up
  have tail := div_le_div_of_nonneg_right (s.enclosed (3*N)).2 (by positivity : (0:ℝ) ≤ 2^N)
  have a := s.tail_mono (by omega : N+r ≤ 2*N)
  unfold allowance
  linarith only [a,up,tail,(s.enclosed r).1,s.label_log N]

theorem allowance_le : ∀ᶠ N : ℕ in atTop, allowance N ≤
    2000*N*Real.log ((N:ℝ)+2) := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ)<2)).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ)<1/3000))
  filter_upwards [h,eventually_ge_atTop 1] with N hn hl
  have n : (1:ℝ) ≤ N := by exact_mod_cast hl
  have t : Schedule.cover (3*N) ≤ 3000*(N:ℝ)^2 := by
    unfold Schedule.cover
    push_cast
    nlinarith [sq_nonneg ((N:ℝ)-1)]
  have b : Schedule.cover (3*N)/(2:ℝ)^N ≤ (N:ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    change (N:ℝ)^1/2^N < 1/3000 at hn
    rw [pow_one,div_lt_iff₀ (by positivity)] at hn
    exact t.trans (by nlinarith [mul_lt_mul_of_pos_left hn (by positivity : (0:ℝ)<N)])
  have lo : (1:ℝ)/2 ≤ Real.log ((N:ℝ)+2) := by
    linarith [Real.log_two_gt_d9,Real.log_le_log (by norm_num : (0:ℝ)<2)
      (show (2:ℝ) ≤ N+2 by linarith)]
  unfold allowance
  nlinarith [mul_le_mul_of_nonneg_left lo (show (0:ℝ) ≤ N-1 by linarith)]

end Thin251
#print axioms Thin251.Schedule.later
#print axioms Thin251.Schedule.sum_cost
#print axioms Thin251.allowance_le
