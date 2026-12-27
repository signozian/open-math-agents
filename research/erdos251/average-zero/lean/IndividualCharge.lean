import FamilyRate
import MeasuredNode
import InfiniteSparse

/-!
No averaging in the multiplier. For each individual multiplier
through the tested bound the normalized mass is smaller than
two to the minus 8192 at every sufficiently long input.
-/
noncomputable section
namespace Average251
open Finset Remote251 Erase251 Zero251 Limit251
open Classical

variable {d n : ℕ} {A : Finset ℕ}

theorem every_hit_expensive (g : Measured) (hn : 2^32 ≤ n)
    (p : 0 < d) (l : d ≤ 2^7296) (s : A ⊆ range n) (h : Hit n d A) :
    10752 < cost (refSum n) A := by
  have b := (first_hit p h).trans l
  by_contra! low
  exact (large_core g hn (by decide : 7296 ≤ 14592) b s low).not_ge
    ((core_le _ _).trans b)

theorem exponential_individual (g : Measured) (hn : 2^32 ≤ n)
    (p : 0 < d) (l : d ≤ 2^7296) :
    (2:ℝ)^15500 * single n d ≤ 1+1600*d := by
  have h : 32 ≤ n := by omega
  have z : single n d = ∑ A ∈ lattice n d 0, weight (refSum n) A := by
    rw [single,← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext A
    rw [mem_filter,lattice,mem_filter]
    simp only [Hit,add_zero]
  rw [z,mul_sum]
  have q := lattice_bound p (show 1/4 ≤ base (refSum n) n by
    linarith only [finite_half h]) 0
  apply le_trans _ (q.trans _)
  · apply sum_le_sum
    intro A ha
    obtain ⟨u,a,e⟩ := mem_filter.mp ha
    rw [add_zero] at e
    have s := mem_powerset.mp u
    have t := every_hit_expensive g hn p l s ⟨a,e⟩
    have i := prefix_pos h le_rfl
    exact (mul_le_mul_of_nonneg_right (exp_cost.trans (Real.exp_le_exp.mpr t.le))
      (weight_pos i s).le).trans (cost_gain i s)
  · linarith only [mul_le_mul_of_nonneg_left (zero_height n)
        (Nat.cast_nonneg (α:=ℝ) d)]

set_option exponentiation.threshold 16000 in
theorem individual (g : Measured) (hn : 2^32 ≤ n)
    (p : 0 < d) (l : d ≤ 2^7296) :
    single n d < 1/2^8192 := by
  have u : (d:ℝ) ≤ 2^7296 := by exact_mod_cast l
  have a : 1+1600*(d:ℝ) ≤ 2^11*2^7296 := by
    have b := one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n:=7296)
    linarith only [u,b]
  have z : (2:ℝ)^15500*(1/2^8192) = 2^(15500-8192) := by
    rw [mul_one_div,div_eq_iff (by positivity),← pow_add]
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ 2^15500 by positivity)
  rw [z]
  apply lt_of_le_of_lt ((exponential_individual g hn p l).trans a)
  rw [← pow_add]
  exact pow_lt_pow_right₀ (by norm_num) (by decide)

end Average251
#print axioms Average251.every_hit_expensive
#print axioms Average251.exponential_individual
#print axioms Average251.individual
