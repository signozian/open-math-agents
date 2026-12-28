import GapBudget26

/-!
An observation is made on a finite list of actual prime gaps.
The displayed inequality uses integers only. Its two open margins
are separated by the certified tail allowance.
-/
noncomputable section
namespace Parity251
open Finset
open Classical

open Remote251

def Clear (n M B R k : ℕ) : Prop :=
  ∀ q : ℕ, 0 < q → q ≤ M → ∀ a : ℤ,
    22*(R:ℤ)*2^k < 49*R*B * |(q:ℤ)*word (n+1) k-a*2^k|+2^k

def Price (n B R k q : ℕ) (a : ℤ) : ℝ :=
  49*(R:ℝ)*B * |(q:ℝ)*word (n+1) k-a*2^k|

variable {n M B R k q : ℕ} {a : ℤ}

theorem clear_real : Clear n M B R k ↔
    ∀ q : ℕ, 0 < q → q ≤ M → ∀ a : ℤ,
      22*(R:ℝ)*2^k < Price n B R k q a+2^k := by
  unfold Clear Price
  refine forall_congr' fun i => ?_
  refine imp_congr_right fun _ => ?_
  refine imp_congr_right fun _ => ?_
  refine forall_congr' fun z => ?_
  norm_cast

theorem off_by_tail (t : Guard n M B R k) (r : q ≤ M) (a : ℤ) :
    |49*(R:ℝ)*B*2^k * |q*G (n+1)-a| - Price n B R k q a| < 2^k := by
  have p := block_identity (n+1) k
  have d : (0:ℝ) ≤ 49*(R:ℝ)*B := by positivity
  have y : 0 ≤ (q:ℝ)*G (n+1+k) :=
    mul_nonneg (by positivity) (G_nonneg _)
  have u : (2:ℝ)^k*(q*G (n+1)-a) =
      ((q:ℝ)*word (n+1) k-a*2^k) + q*G (n+1+k) := by
    linear_combination (q:ℝ)*p
  unfold Price
  rw [mul_assoc (49*(R:ℝ)*B),← mul_sub,abs_mul,abs_of_nonneg d,
    ← abs_of_pos (by positivity : (0:ℝ)<2^k),← abs_mul,u,
    abs_of_pos (by positivity : (0:ℝ)<2^k)]
  have f : (49:ℝ)*R*B*((q:ℝ)*G (n+1+k)) < 2^k := by
    have b : (q:ℝ)*G (n+1+k) ≤ M*(cap (n+1+k):ℝ) :=
      mul_le_mul (by exact_mod_cast r) (gap_bound _) (G_nonneg _) (by positivity)
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left b d) ?_
    rw [← mul_assoc]
    exact_mod_cast t
  have v := abs_abs_sub_abs_le_abs_sub
    (((q:ℝ)*word (n+1) k-a*2^k)+q*G (n+1+k)) ((q:ℝ)*word (n+1) k-a*2^k)
  rw [add_sub_cancel_left,abs_of_nonneg y] at v
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left v d) f

end Parity251
#print axioms Parity251.clear_real
#print axioms Parity251.off_by_tail
