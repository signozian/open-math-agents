import PrimeGuard

/-!
Both directions use the same genuine continuation estimate.
The real comparison is used only in the proof, not in bitAt.
-/
noncomputable section
namespace Carry251
open Remote251

variable {Q p j i : ℕ}

theorem Admissible.approximate (a : Admissible Q p j) (b : i ≤ 16*Q)
    (n : 1000000 ≤ Q) :
    |(headValue Q p j i:ℝ)/((2^depth Q p:ℕ):ℝ)-coeff Q p j*G i| < 1/12 := by
  let k := depth Q p
  let m := coeff Q p j
  have v : 0 < (2:ℝ)^k := by positivity
  have h := block_identity i k
  have z : (word i k:ℝ)/2^k-G i = -G (i+k)/2^k := by
    field_simp
    linarith only [h]
  unfold headValue
  push_cast
  change |(m:ℝ)*word i k/2^k-m*G i| < 1/12
  rw [mul_div_assoc,← mul_sub,z,← mul_div_assoc,abs_div,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg _),abs_neg,abs_of_nonneg (G_nonneg _),abs_of_pos v,
    div_lt_iff₀ v]
  change (m:ℝ)*G (i+k) < 1/12*2^k
  have r : 12*(m:ℝ)*G (i+k)<2^k := a.precision b n
  linarith only [r]

def integerPart (m i : ℕ) : ℤ := (m:ℤ)*((pre i:ℤ)+Remote251.p i)

theorem shift_real (m i : ℕ) :
    (m:ℝ)*G i=2^i*(m*classicalTotal)-integerPart m i := by
  rw [G,T,← classicalTotal_eq,integerPart]
  push_cast
  ring

theorem Admissible.detect (a : Admissible Q p j) (n : 1000000 ≤ Q)
    (v : Visit classicalTotal Q (coeff Q p j)) :
    ∃ i : ℕ, Q ≤ i ∧ i ≤ 16*Q ∧ Odd (bitAt Q p j i) := by
  obtain ⟨i,h,l,c⟩ := v
  refine ⟨i,h,l,read_odd (by positivity) (a.approximate l n) ?_⟩
  intro z
  rw [shift_real,sub_sub]
  simpa only [Int.cast_add] using c (integerPart (coeff Q p j) i + z)

theorem Admissible.reference (a : Admissible Q p j) (n : 1000000 ≤ Q)
    (l : i ≤ 16*Q) {z : ℤ} (e : (coeff Q p j:ℝ)*classicalTotal=z) :
    ¬ Odd (bitAt Q p j i) := by
  have t := a.approximate l n
  rw [shift_real,e] at t
  apply read_even (by positivity) ((2:ℤ)^i*z-integerPart (coeff Q p j) i)
  push_cast at t ⊢
  exact t

end Carry251
#print axioms Carry251.Admissible.approximate
#print axioms Carry251.shift_real
#print axioms Carry251.Admissible.detect
#print axioms Carry251.Admissible.reference
