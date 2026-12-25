import Hybrid

/-!
An explicit bound on the cumulative omitted heights in a band of
prime ranks. All quantities in the bound are finite.
-/
noncomputable section
namespace Phase251
open Finset Remote251

def heightBudget (N : ℕ) : ℝ :=
  (p (3*N+1):ℝ) - p (N+1) + 100*((p (3*N+1):ℝ)+8)^2/2^N

theorem sum_heights (N : ℕ) :
    (∑ j ∈ range N, G (N+j+1)) ≤ heightBudget N := by
  let f (i : ℕ) := (p (N+i+1):ℝ)+G (N+i+1)
  have step (i : ℕ) : G (N+i+1) = f (i+1)-f i := by
    dsimp only [f]
    rw [← Nat.add_assoc N i 1,G_succ (N+i+1),g,Nat.cast_sub (p_strictMono.monotone (Nat.le_succ _))]
    ring
  simp_rw [step]
  rw [sum_range_sub]
  have h := Hybrid251.one_span (2*N+1) N
  rw [show 2*N+1+N=3*N+1 by omega] at h
  have tail := div_le_div_of_nonneg_right (terminal_bound (3*N+1)) (by positivity : (0:ℝ) ≤ 2^N)
  have inc : (p (2*N+1):ℝ) ≤ p (3*N+1) := by
    exact_mod_cast p_strictMono.monotone (by omega : 2*N+1 ≤ 3*N+1)
  unfold f heightBudget
  rw [show N+N=2*N by omega,Nat.add_zero]
  linarith only [h,tail,inc,G_pos (N+1)]

theorem band_error {f P e : ℕ → ℂ} {b : ℕ → ℝ} {N : ℕ} {L : ℂ} {C : ℝ}
    (eq : ∀ i ∈ range N, f i - L = P i - P (i+1) + e i)
    (left : ‖P 0‖ ≤ C) (right : ‖P N‖ ≤ C)
    (cost : ∀ i ∈ range N, ‖e i‖ ≤ b i) :
    ‖(∑ i ∈ range N, f i) - N*L‖ ≤ 2*C + ∑ i ∈ range N, b i := by
  have h := sum_congr rfl eq
  have sub : (∑ i ∈ range N, (P i-P (i+1))) = P 0-P N := by
    have swap (i : ℕ) : P i-P (i+1) = -(P (i+1)-P i) := (neg_sub _ _).symm
    simp_rw [swap]
    rw [sum_neg_distrib,sum_range_sub,neg_sub]
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,sum_add_distrib,sub] at h
  rw [h,two_mul]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add left right))
    ((norm_sum_le _ _).trans (sum_le_sum cost)))

end Phase251
#print axioms Phase251.sum_heights
#print axioms Phase251.band_error
