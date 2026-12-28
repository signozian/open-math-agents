import IntegerEdge

/-!
Every adjacent change adds two exact prime labels. Clearing
the dyadic powers on four successive rows has only linear
height in the largest label.
-/
noncomputable section
namespace Projective251
open Finset Remote251 Erase251 Zero251 Limit251 Average251 Interval251
open Classical

def scale (n : ℕ) : ℝ := 2^(2*(n+3))
def rise (n : ℕ) : ℕ := 2*p (2*n)+p (2*n+1)

variable {n i j : ℕ}

theorem unroll (n : ℕ) : (2:ℝ)^(2*n)*refSum n = bits n := by
  rw [refSum,truncated,bare_length,mul_div_cancel₀ _ (by positivity),bits]

theorem bits_step (n : ℕ) : bits (n+1) = 4*bits n + rise n := by
  rw [bits,bits,rise,show 2*(n+1) = (2*n+1)+1 by omega]
  simp only [closed,notMem_empty,if_false]
  ring

theorem increment (n : ℕ) :
    (2:ℝ)^(2*(n+1))*(refSum (n+1)-refSum n) = rise n := by
  rw [mul_sub,unroll,bits_step]
  push_cast
  rw [show 2*(n+1)=2*n+2 by omega,pow_add]
  linarith only [unroll n]

theorem reference_strict : StrictMono refSum := by
  apply strictMono_nat_of_lt_succ
  intro i
  have p : 0 < rise i := by
    have a : 0 < Remote251.p (2*i+1) := (Nat.prime_nth_prime _).pos
    unfold rise
    omega
  have t : (0:ℝ) < 2^(2*(i+1))*(refSum (i+1)-refSum i) :=
    (increment i).symm ▸ Nat.cast_pos.mpr p
  exact sub_pos.mp (pos_of_mul_pos_right t (by positivity))

theorem rise_bound (h : i < n+3) : (rise i:ℝ) ≤ 3*height n := by
  have l : p (2*i) ≤ sizeAt n := p_strictMono.monotone (by omega)
  have r : p (2*i+1) ≤ sizeAt n := p_strictMono.monotone (by omega)
  unfold height
  exact_mod_cast (show rise i ≤ 3*sizeAt n by unfold rise;omega)

theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale;positivity

theorem short_step (l : n ≤ i) (h : i < n+3) :
    scale n*(refSum (i+1)-refSum i) ≤ 48*height n := by
  have w : scale n ≤ 16*(2:ℝ)^(2*(i+1)) := by
    rw [scale,show (16:ℝ)=2^4 by norm_num,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have z := mul_le_mul_of_nonneg_right w (sub_nonneg.mpr
    (reference_strict.monotone (Nat.le_succ i)))
  rw [mul_assoc (16:ℝ),increment] at z
  linarith only [z,rise_bound h]

end Projective251
#print axioms Projective251.unroll
#print axioms Projective251.bits_step
#print axioms Projective251.increment
#print axioms Projective251.reference_strict
#print axioms Projective251.rise_bound
#print axioms Projective251.scale_pos
#print axioms Projective251.short_step
