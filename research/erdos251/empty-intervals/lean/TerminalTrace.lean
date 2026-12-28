import HitDenominator

/-!
Erase the dependence on the omitted positions. Only the order of
the mask remains in the radius of a necessary terminal test.
-/
noncomputable section
namespace Interval251
open Finset Remote251 Erase251 Zero251 Limit251 Average251
open Classical

variable {A : Finset ℕ} {n m j : ℕ}

def bits (n : ℕ) := closed ∅ (2*n)

theorem bits_odd (p : 0 < n) : Odd (bits n) := by
  unfold bits
  exact Peak251.kept_odd (by rw [bare_length]; omega)

theorem term_scale (n : ℕ) :
    (2:ℝ)^n * (reference n+(closed ∅ n:ℝ)) = bits n := by
  rw [reference,expand_walk,sub_add_cancel,bare_length,refSum,truncated,bare_length,
    bits,two_mul,pow_add]
  field_simp

theorem hit_terminal (s : A ⊆ range n) (h : Hit n m A) :
    ∃ z : ℤ, (2:ℝ)^A.card * |(m:ℝ)*reference n-z| ≤ 1/8 := by
  obtain ⟨z,p⟩ := h
  have e : A.card+kept A n=n := by
    have t := size_eq A n
    rw [inter_eq_right.mpr s] at t
    omega
  refine ⟨2^(kept A n)*z-m*(closed A n:ℤ),?_⟩
  rw [reference,← same_suffix s,expand_walk]
  push_cast
  rw [show (m:ℝ)*(2^kept A n * truncated A (2*n) - closed A n) -
      (2^kept A n*z - (m:ℝ)*closed A n) =
      2^kept A n * ((m:ℝ)*truncated A (2*n)-z) by ring,
    abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^kept A n),← mul_assoc,← pow_add,e]
  apply (mul_le_mul_of_nonneg_left p (by positivity : (0:ℝ) ≤ 2^n)).trans
  rw [← mul_div_assoc,radial]

theorem terminal_integer (s : A ⊆ range n) (h : Hit n m A) (l : j ≤ A.card) :
    ∃ z : ℤ, |(m:ℤ)*bits n-2^n*z| ≤ (2:ℤ)^(n-j) := by
  obtain ⟨a,b⟩ := hit_terminal s h
  have u : j ≤ n := l.trans (by simpa using card_le_card s)
  have c := (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) l)
    (abs_nonneg ((m:ℝ)*reference n-a))).trans b
  let z : ℤ := a+m*(closed ∅ n:ℤ)
  have t : (m:ℝ)*bits n-2^n*z = 2^n*((m:ℝ)*reference n-a) := by
    unfold z
    push_cast
    rw [← term_scale n]
    ring
  refine ⟨z,?_⟩
  have v : |(m:ℝ)*bits n-2^n*z| ≤ 2^(n-j) := by
    rw [t,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^n),
      show (2:ℝ)^n = 2^(n-j)*2^j by rw [← pow_add,Nat.sub_add_cancel u],mul_assoc]
    exact mul_le_of_le_one_right (by positivity) (c.trans (by norm_num))
  exact_mod_cast v

end Interval251
#print axioms Interval251.bits_odd
#print axioms Interval251.term_scale
#print axioms Interval251.hit_terminal
#print axioms Interval251.terminal_integer
