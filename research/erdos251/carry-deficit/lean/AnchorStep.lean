import TransferMargin

/-!
The shift used below is the product of the dual multiplier with
a power of two. Its size and its error are controlled separately.
-/
noncomputable section
namespace Carry251
open Remote251 Collision251

set_option exponentiation.threshold 8192 in
theorem anchor_numbers :
    0 < multiplier ∧
    8*accuracy*2^1000 ≤ 2^1120 ∧
    8*accuracy*2^1000*multiplier ≤ 2^4096 ∧
    accuracy*(2^2304*multiplier) ≤ 2^4096 := by
  unfold accuracy multiplier
  decide

variable {Q a h : ℕ}
set_option exponentiation.threshold 8192

theorem anchor_scale (q : 4096 ≤ Q) (p : 0 < a)
    (b : a ≤ 2^1000) : Scale Q (8*accuracy*a*multiplier) := by
  obtain ⟨f,_,g,_⟩ := anchor_numbers
  refine ⟨le_trans (by decide : 32 ≤ 4096) q,by unfold accuracy; positivity,?_⟩
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ b))
  exact g.trans (Nat.pow_le_pow_right (by decide)
    (q.trans (Nat.le_mul_of_pos_left _ (by decide))))

theorem shift_cost (s : 4096+h ≤ Q) :
    4*(accuracy:ℝ)*((2^2304*(multiplier*2^h):ℕ):ℝ) ≤ ((4*2^Q:ℕ):ℝ) := by
  have t : accuracy*(2^2304*(multiplier*2^h)) ≤ 2^Q := by
    rw [← mul_assoc (2^2304),← mul_assoc]
    exact le_trans (Nat.mul_le_mul_right _ anchor_numbers.2.2.2)
      (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) s)
  rw [mul_assoc]
  exact_mod_cast Nat.mul_le_mul_left 4 t

theorem protected_lower {x : ℝ}
    (v : Protected x multiplier upperInteger (2^1120) 2304)
    (p : 0 < a) :
    1 ≤ ((2^2304:ℕ):ℝ)*(a*((upperInteger:ℝ)-multiplier*x)) := by
  have l := one_le_mul_of_one_le_of_one_le (show (1:ℝ) ≤ a by exact_mod_cast p) v.left
  rw [Nat.cast_pow,Nat.cast_ofNat,mul_left_comm]
  exact l

theorem protected_upper {x : ℝ}
    (v : Protected x multiplier upperInteger (2^1120) 2304)
    (s : a ≤ 2^1000) :
    8*(accuracy:ℝ)*(a*((upperInteger:ℝ)-multiplier*x)) ≤ 1 := by
  let y := (upperInteger:ℝ)-multiplier*x
  have p : 0 < y := pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) v.left)
    (by positivity)
  have r : 8*(accuracy:ℝ)*a ≤ ((2^1120:ℕ):ℝ) := by
    exact_mod_cast (Nat.mul_le_mul_left (8*accuracy) s).trans anchor_numbers.2.1
  rw [← mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_right r p.le)
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^2304)
  rw [mul_left_comm, mul_one]
  exact le_trans (le_add_of_nonneg_right (by norm_num)) v.right

end Carry251
#print axioms Carry251.anchor_numbers
#print axioms Carry251.anchor_scale
#print axioms Carry251.shift_cost
#print axioms Carry251.protected_lower
#print axioms Carry251.protected_upper
