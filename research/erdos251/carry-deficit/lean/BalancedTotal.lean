import ThinBoundary

/-!
The finite average is over all further multipliers and the full
set of ordered pairs, including repetitions of any gap.
-/
noncomputable section
namespace Carry251
open Finset
open Classical

variable {Q r a : ℕ}

theorem deviation_sum (h : Scale Q a) (w : Window Q r) :
    2*(observed Q a r:ℝ)-baseline Q r =
      ∑ v ∈ twins Q r, (((menu Q).card:ℝ)-2*(missing Q a v.1).card) := by
  rw [h.observed_sum w,Nat.cast_sum,mul_sum]
  have k : (baseline Q r:ℝ) = ∑ _v ∈ twins Q r, ((menu Q).card:ℝ) := by
    rw [sum_const,nsmul_eq_mul,baseline,Nat.cast_mul]
  rw [k,← sum_sub_distrib]
  refine sum_congr rfl (fun v _ => ?_)
  have u : (missing Q a v.1).card ≤ (menu Q).card := card_filter_le _ _
  rw [Nat.cast_sub u]
  ring

theorem boundary_sum (w : Window Q r) (l : 3000000000000000 ≤ Q)
    (u : Q ≤ 16000000000000000) :
    (∑ v ∈ twins Q r, (((menu Q).card:ℝ)+
          errorRate*early r v.1*(menu Q).card)) ≤ 4097*(baseline Q r:ℝ) := by
  have e : (errorRate:ℝ)*(∑ v ∈ twins Q r, (early r v.1:ℝ)) ≤
      4096*((twins Q r).card:ℝ) := by exact_mod_cast w.boundary l u
  have x := mul_le_mul_of_nonneg_right e (Nat.cast_nonneg (α:=ℝ) (menu Q).card)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_mul,← mul_sum,baseline,Nat.cast_mul]
  linarith only [x]

theorem Level.deviation (g : Level Q r a) (h : Scale Q a) (w : Window Q r)
    (l : 3000000000000000 ≤ Q) (u : Q ≤ 16000000000000000) :
    (errorRate:ℝ)*|2*(observed Q a r:ℝ)-baseline Q r| ≤ 4097*(baseline Q r:ℝ) := by
  rw [deviation_sum h w]
  apply le_trans _ (boundary_sum w l u)
  apply le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _)
    (Nat.cast_nonneg (α:=ℝ) errorRate))
  rw [mul_sum]
  exact sum_le_sum (fun _ p => g.point (mem_product.mp (mem_filter.mp p).1).1)

theorem Level.within (g : Level Q r a) (h : Scale Q a) (w : Window Q r)
    (l : 3000000000000000 ≤ Q) (u : Q ≤ 16000000000000000) :
    1000000000*|2*(observed Q a r:ℝ)-baseline Q r| < (baseline Q r:ℝ) := by
  have p : 0 < (baseline Q r:ℝ) := by
    exact_mod_cast base_positive (by omega : 0 < Q) r
  have t := g.deviation h w l u
  norm_num only [errorRate,Nat.cast_ofNat] at t
  linarith only [p,t]

end Carry251
#print axioms Carry251.deviation_sum
#print axioms Carry251.boundary_sum
#print axioms Carry251.Level.deviation
#print axioms Carry251.Level.within
