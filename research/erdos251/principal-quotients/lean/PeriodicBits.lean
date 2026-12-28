import Mathlib

/-!
A geometric sum in base two marks precisely the multiples of a
given step. The quotient form is fast to evaluate in the kernel.
-/
noncomputable section
namespace Principal251
open Finset
open Classical

def rep (m k : ℕ) := (2^(m*k)-1)/(2^m-1)

private def build (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => 1+2^m*build m k

variable {m i k : ℕ}

private theorem build_spec (m k : ℕ) : build m k*(2^m-1)+1 = 2^(m*k) := by
  induction k with
  | zero => simp [build]
  | succ k ih =>
    have p : 0 < 2^m := by positivity
    rw [build,Nat.mul_succ,pow_add]
    have a := congrArg (fun x : ℕ => x*2^m) ih
    nlinarith only [a,show 2^m-1+1=2^m by omega]

theorem rep_step (h : 0 < m) (k : ℕ) : rep m (k+1) = 1+2^m*rep m k := by
  have eq (j : ℕ) : rep m j = build m j := by
    unfold rep
    apply Nat.div_eq_of_eq_mul_left
    · have x := Nat.one_lt_two_pow h.ne'
      omega
    · have := build_spec m j
      omega
  rw [eq,eq,build]

theorem rep_bit (h : 0 < m) (a : i < m*k) :
    (rep m k).testBit i = true ↔ m ∣ i := by
  induction k generalizing i with
  | zero => simp at a
  | succ k ih =>
    have r : 1 < 2^m := Nat.one_lt_two_pow h.ne'
    by_cases l : i < m
    · have w := Nat.testBit_mod_two_pow (rep m (k+1)) m i
      simp only [l,decide_true,Bool.true_and] at w
      rw [← w,rep_step h,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt r]
      have one : Nat.testBit 1 i = true ↔ 0=i := by
        simpa only [pow_zero,decide_eq_true_eq] using
          (show (2^0:ℕ).testBit i = true ↔ 0=i by rw [Nat.testBit_two_pow,decide_eq_true_eq])
      rw [one]
      exact ⟨fun e => e ▸ dvd_zero m,fun v => by
        by_contra ne
        exact l.not_ge (Nat.le_of_dvd (by omega) v)⟩
    have b : i-m < m*k := by rw [Nat.mul_succ] at a;omega
    have w := Nat.testBit_add (rep m (k+1)) (i-m) m
    rw [Nat.sub_add_cancel (by omega)] at w
    rw [w,rep_step h,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt r,
      zero_add,ih b,Nat.dvd_sub_iff_left (by omega) (dvd_refl m)]

end Principal251
#print axioms Principal251.rep_step
#print axioms Principal251.rep_bit
