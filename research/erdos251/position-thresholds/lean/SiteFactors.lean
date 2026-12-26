import PastPhase

/-!
Write the normalized folded gap phase as a product of single-position
factors, keeping both end coefficients explicit.
-/
noncomputable section
namespace Bridge251
open Finset Remote251 Phase251

def phase (d n k : ℕ) := rot (d * (word n k:ℝ) / 2^k)

theorem site_sum (n k : ℕ) :
    (word n (k+1):ℝ) / 2^(k+1) =
      -(p n:ℝ)/2 + (∑ i ∈ range k, (p (n+i+1):ℝ)/2^(i+2))
        + (p (n+k+1):ℝ)/2^(k+1) := by
  have gap (j : ℕ) : (g j:ℝ) = p (j+1) - (p j:ℝ) := by
    rw [g,Nat.cast_sub (p_strictMono.monotone (Nat.le_succ _))]
  induction k with
  | zero =>
    simp only [word,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_zero,
      Nat.add_zero,sum_range_zero,gap]
    ring
  | succ k ih =>
    rw [sum_range_succ,word,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,gap,
      ← Nat.add_assoc n k 1]
    simp only [pow_succ] at ih ⊢
    linear_combination ih

theorem phase_factors (d n k : ℕ) :
    phase d n (k+1) =
      rot (d * (-(p n:ℝ)/2)) *
      (∏ i ∈ range k, rot (d * ((p (n+i+1):ℝ)/2^(i+2)))) *
      rot (d * ((p (n+k+1):ℝ)/2^(k+1))) := by
  have prod_id (f : ℕ → ℝ) (l : ℕ) : rot (∑ i ∈ range l, f i) =
      ∏ i ∈ range l, rot (f i) := by
    induction l with
    | zero => simp
    | succ l ih => rw [sum_range_succ,rot_add,ih,prod_range_succ]
  rw [phase,mul_div_assoc,site_sum,mul_add,mul_add,mul_sum,rot_add,rot_add,prod_id]

theorem phase_grid (d n k : ℕ) (ok : Grid d) :
    phase d n k = rot (-(rate d k * G (n+k))) := by
  obtain ⟨z,hz⟩ := ok n
  have h : (d:ℝ) * (word n k:ℝ) / 2^k = (z:ℝ) + -(rate d k * G (n+k)) := by
    rw [← hz,rate]
    field_simp
    linear_combination -(d:ℝ) * block_identity n k
  rw [phase,h,rot_add,rot_int,one_mul]

theorem terminal_error (d n k : ℕ) (ok : Grid d) :
    ‖phase d n k - 1‖ ≤ (2*Real.pi * rate d k) * G (n+k) := by
  have ha : 0 ≤ rate d k := by unfold rate; positivity
  have h := rot_bound (-(rate d k * G (n+k))) 0
  rw [rot_zero,sub_zero,abs_neg,abs_of_nonneg (mul_nonneg ha (G_pos _).le),
    ← mul_assoc] at h
  rw [phase_grid _ _ _ ok]
  exact h

end Bridge251
#print axioms Bridge251.site_sum
#print axioms Bridge251.phase_factors
#print axioms Bridge251.terminal_error
