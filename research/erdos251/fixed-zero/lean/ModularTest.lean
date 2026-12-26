import Equivalent

/-!
This is the executable residue comparison. The weighted numerator,
modulus, radius comparison and final threshold use natural numbers.
-/
namespace Zero251
open Finset Erase251 Remote251

def close (a m scale : ℕ) : Bool :=
  decide (scale*(a%m) ≤ m ∨ scale*(m-a%m) ≤ m)

theorem close_iff (a m scale : ℕ) (hm : 0 < m) :
    close a m scale = true ↔
    ∃ z : ℤ, (scale:ℝ)*|(a:ℝ) - z*m| ≤ m := by
  have up := Nat.mod_lt a hm
  have e : (a%m:ℕ) + (m:ℝ)*(a/m:ℕ) = (a:ℝ) := by exact_mod_cast Nat.mod_add_div a m
  have t : ((a%m:ℕ):ℝ) < m := by exact_mod_cast up
  have p := Nat.cast_nonneg (α:=ℝ) (a%m)
  simp only [close,decide_eq_true_eq]
  constructor
  · rintro (h|h)
    · refine ⟨(a/m:ℕ),?_⟩
      rw [Int.cast_natCast,show (a:ℝ) - (a/m:ℕ)*(m:ℝ) = (a%m:ℕ) by linarith only [e],
          abs_of_nonneg p]
      exact_mod_cast h
    · refine ⟨((a/m:ℕ):ℤ)+1,?_⟩
      have u : (a:ℝ)-(((a/m:ℕ):ℝ)+1)*m = -((m:ℝ)-(a%m:ℕ)) := by linarith only [e]
      rw [Int.cast_add,Int.cast_natCast,Int.cast_one,u,abs_neg,abs_of_nonneg (sub_nonneg.mpr t.le),
        ← Nat.cast_sub up.le]
      exact_mod_cast h
  · rintro ⟨z,h⟩
    by_cases le : z ≤ ((a/m:ℕ):ℤ)
    · left
      have u : (z:ℝ) ≤ (a/m:ℕ) := by
        simpa only [Int.cast_natCast] using (Int.cast_le (R:=ℝ)).mpr le
      have l : ((a%m:ℕ):ℝ) ≤ |(a:ℝ)-z*m| :=
        le_trans (by linarith only [e,mul_le_mul_of_nonneg_right u (Nat.cast_nonneg (α:=ℝ) m)])
          (le_abs_self _)
      exact_mod_cast (mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) scale)).trans h
    · right
      have u : ((a/m:ℕ):ℝ)+1 ≤ z := by
        have t' : ((a/m:ℕ):ℤ)+1 ≤ z := by omega
        simpa only [Int.cast_natCast,Int.cast_add,Int.cast_one] using (Int.cast_le (R:=ℝ)).mpr t'
      have l : ((m-a%m:ℕ):ℝ) ≤ |(a:ℝ)-z*m| := by
        rw [Nat.cast_sub up.le]
        apply le_trans _ (neg_le_abs _)
        linarith only [e,mul_le_mul_of_nonneg_right u (Nat.cast_nonneg (α:=ℝ) m)]
      exact_mod_cast (mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) scale)).trans h

noncomputable def check (n k d : ℕ) (A : Finset ℕ) :=
  close (d * closed A (2*n)) (2^(2*n-k)) (8*2^n)

theorem exact_check {n k d : ℕ} {A : Finset ℕ} (sub : A ⊆ range (2*n)) (num : A.card = k) :
    check n k d A = true ↔ Hit n d A := by
  rw [check,close_iff _ _ _ (by positivity),Hit,truncated,kept_eq _ _ sub,num,radius]
  apply exists_congr
  intro z
  push_cast
  rw [← mul_div_assoc,div_sub' (by positivity : (2:ℝ)^(2*n-k) ≠ 0),mul_comm ((2:ℝ)^(2*n-k)) (z:ℝ),abs_div,
    abs_of_pos (by positivity : (0:ℝ) < 2^(2*n-k))]
  have p : (0:ℝ) < 2^n := by positivity
  have q : (0:ℝ) < 2^(2*n-k) := by positivity
  field_simp

end Zero251
#print axioms Zero251.close_iff
#print axioms Zero251.exact_check
