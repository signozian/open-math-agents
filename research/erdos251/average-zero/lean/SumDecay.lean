import BandDecay

/-!
The bound holds on every finite set in the tail. No convergence
hypothesis on the denominators or on the masks is needed.
-/
noncomputable section
namespace Average251
open Finset Remote251 Erase251 Zero251 Limit251
open Classical

variable {r : ℝ} {k i : ℕ}

theorem decay_later (p : 0 ≤ r) (q : r ≤ 8/9) (h : 100 ≤ k) (j : ℕ) :
    decay r (k+j) ≤ decay r k * (15/16)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc,pow_succ (15/16:ℝ),← mul_assoc]
    exact (decay_step p q (by omega : 100 ≤ k+j)).trans
      (mul_le_mul_of_nonneg_right ih (by norm_num))

theorem sum_decay (s : Finset ℕ) (p : 0 ≤ r) (q : r ≤ 8/9) (h : 100 ≤ k)
    (u : ∀ i ∈ s, k ≤ i) :
    (∑ i ∈ s, decay r i) ≤ 16*decay r k := by
  have a : s ⊆ Ico k (s.sup id + 1) := by
    intro i hi
    have b : i ≤ s.sup id := le_sup (f:=id) hi
    exact mem_Ico.mpr ⟨u i hi,by omega⟩
  apply le_trans (sum_le_sum_of_subset_of_nonneg a (fun i _ _ => decay_pos p i))
  rw [sum_Ico_eq_sum_range]
  apply le_trans (sum_le_sum (fun j _ => decay_later p q h j))
  rw [← mul_sum,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (decay_pos p _)
  have geom (m : ℕ) : (∑ i ∈ range m, (15/16:ℝ)^i) ≤ 16 := by
    linarith only [geom_sum_mul (15/16:ℝ) m,show (0:ℝ) ≤ (15/16:ℝ)^m by positivity]
  exact geom _

theorem middle_compare (k : ℕ) :
    2*(((k:ℝ)+1)*pressure k) ≤ 2^k * decay (2/3) k := by
  have z : 2^28*((k:ℝ)+1)*(k:ℝ)^3 ≤ 2^32*((k:ℝ)+1)^4 := by
    have a := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) k)
      (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)) 3
    linarith only [mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ (k:ℝ)+1),
      show (0:ℝ) ≤ ((k:ℝ)+1)^4 by positivity]
  unfold decay pressure
  rw [mul_left_comm (2^k:ℝ),← mul_pow,show (2:ℝ)*(2/3)=4/3 by norm_num]
  linarith only [mul_le_mul_of_nonneg_right z (show 0 ≤ (4/3:ℝ)^k by positivity)]

theorem upper_compare (k : ℕ) :
    2*pressure (2*k) ≤ 2^k * decay (8/9) k := by
  have z : 2^31*(k:ℝ)^3 ≤ 2^32*((k:ℝ)+1)^4 := by
    have a := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) k)
      (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)) 3
    have b := pow_le_pow_right₀ (show (1:ℝ) ≤ k+1 by simp) (by decide : 3 ≤ 4)
    linarith only [a,b,show (0:ℝ) ≤ ((k:ℝ)+1)^4 by positivity]
  unfold decay pressure
  rw [mul_left_comm (2^k:ℝ),← mul_pow,pow_mul,show (2:ℝ)*(8/9)=(4/3)^2 by norm_num]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right z (show 0 ≤ ((4/3:ℝ)^2)^k by positivity)]

end Average251
#print axioms Average251.sum_decay
#print axioms Average251.middle_compare
#print axioms Average251.upper_compare
