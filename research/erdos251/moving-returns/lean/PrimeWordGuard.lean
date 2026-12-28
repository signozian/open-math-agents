import Remote

/-!
The large word needs two independent long precisions. The prime
count bound at 2^40 controls the next 128 terms. Their remaining
tail is discounted far enough for the polynomial bound to suffice.
-/
noncomputable section
namespace Parity251
open Finset
open Classical

open Remote251

theorem enough : 4294967682 ≤ Nat.primeCounting (2^40) := by
  have p : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have v := Chebyshev.pi_ge (2^40)
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at v
  have g : Real.log ((2:ℝ)^40+1) ≤ 41*Real.log 2 := by
    have u := Real.log_le_log (by positivity : (0:ℝ)<2^40+1)
      (by norm_num : (2:ℝ)^40+1 ≤ 2^41)
    rw [Real.log_pow] at u
    exact_mod_cast u
  apply Nat.cast_le (α:=ℝ) |>.mp
  apply le_trans _ v
  rw [le_div_iff₀ (by positivity)]
  norm_num at g ⊢
  linarith only [g,p]

theorem bounded_label {n : ℕ} (h : n ≤ 4294967680) :
    (p n:ℝ) ≤ 2^40 := by
  by_contra! l
  have e : 2^40 < p n := by exact_mod_cast l
  have b := enough.trans (Nat.monotone_primeCounting e.le)
  rw [p,Prior.pi_nth] at b
  omega

theorem loose_tail {n : ℕ} (h : n ≤ 4294967680) : T n < 2^72 := by
  have a := G_le_poly n
  unfold G at a
  have y : (n:ℝ) ≤ 4294967680 := by exact_mod_cast h
  have b := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ n+2)
    (show (n:ℝ)+2 ≤ 4294967680+2 by linarith only [y]) 2
  linarith only [a,b,y,bounded_label h]

theorem tail_rec (n : ℕ) : 2*T n = p n + T (n+1) := by
  rw [T,T,pre,pow_succ]
  push_cast
  ring

theorem tail_forward (n r : ℕ) (h : n+r ≤ 4294967680) :
    (2:ℝ)^r*(T n-2^40) ≤ T (n+r)-2^40 := by
  induction r generalizing n with
  | zero => simp
  | succ r ih =>
    rw [pow_succ,show n+r.succ=(n+1)+r by omega]
    apply le_trans _ (ih (n+1) (by omega))
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [tail_rec n,bounded_label (n:=n) (by omega)]

theorem long_guard {n : ℕ} (h : n ≤ 4294967552) :
    0 ≤ T n ∧ T n < 2^41 := by
  have v := G_nonneg n
  unfold G at v
  have t := tail_forward n 128 (by omega)
  have r := loose_tail (n:=n+128) (by omega)
  constructor
  · linarith only [v,Nat.cast_nonneg (α:=ℝ) (p n)]
  · linarith only [t,r]

end Parity251
#print axioms Parity251.enough
#print axioms Parity251.bounded_label
#print axioms Parity251.loose_tail
#print axioms Parity251.tail_rec
#print axioms Parity251.tail_forward
#print axioms Parity251.long_guard
