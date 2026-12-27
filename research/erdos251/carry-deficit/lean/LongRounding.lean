import ShortReturnTest

/-!
A uniform test for irrational real numbers. Throughout a long
block, errors strictly smaller than one third force the nearest
integer to double exactly.
-/
noncomputable section
namespace Carry251

def Visit (x : ℝ) (Q m : ℕ) : Prop :=
  ∃ i : ℕ, Q ≤ i ∧ i ≤ 16*Q ∧ ∀ z : ℤ, 1/3 ≤ |(2:ℝ)^i*(m*x)-z|

def Band (x : ℝ) (Q : ℕ) : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ 2^(3*Q) → Visit x Q m

structure Approx (x : ℝ) (Q b : ℕ) (a : ℤ) : Prop where
  positive : 0 < b
  bounded : b ≤ 2^(4*Q)
  close : (2:ℝ)^(15*Q)*|(b:ℝ)*x-a| < 1

theorem one_third {x : ℝ} {a b : ℤ}
    (u : |x-a| < 1/3) (v : |2*x-b| < 1/3) : b = 2*a := by
  by_contra h
  have e : (1:ℝ) ≤ |(b:ℝ)-2*a| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr h)
  apply e.not_gt
  rw [abs_lt]
  constructor <;> linarith only [abs_lt.mp u,abs_lt.mp v]

theorem block_near {x : ℝ} {n : ℕ}
    (h : ∀ i : ℕ, i ≤ n → ∃ z : ℤ, |(2:ℝ)^i*x-z| < 1/3) :
    ∃ a : ℤ, (2:ℝ)^n*|x-a| < 1 := by
  choose z hz using h
  have scale (i : ℕ) (hi : i ≤ n) : (z i hi:ℝ) = 2^i*(z 0 (Nat.zero_le n):ℝ) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have v := hz (i+1) hi
      rw [pow_succ',mul_assoc] at v
      rw [one_third (hz i (by omega)) v]
      push_cast
      rw [ih (by omega),pow_succ',mul_assoc]
  have t := hz n le_rfl
  rw [scale,← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^n)] at t
  exact ⟨_,t.trans (by norm_num)⟩

theorem failed {x : ℝ} {Q : ℕ} (h : ¬ Band x Q) :
    ∃ b : ℕ, ∃ a : ℤ, Approx x Q b a := by
  unfold Band Visit at h
  push Not at h
  obtain ⟨m,mp,mb,r⟩ := h
  have f (i : ℕ) (hi : i ≤ 15*Q) :
      ∃ z : ℤ, |(2:ℝ)^i*(2^Q*(m*x))-z| < 1/3 := by
    rw [← mul_assoc,← pow_add]
    exact r _ (by omega) (by omega)
  obtain ⟨a,c⟩ := block_near f
  refine ⟨2^Q*m,a,⟨by positivity,?_,?_⟩⟩
  · rw [show 4*Q=Q+3*Q by omega,pow_add]
    exact Nat.mul_le_mul_left _ mb
  · push_cast
    rw [mul_assoc]
    exact c

end Carry251
#print axioms Carry251.one_third
#print axioms Carry251.block_near
#print axioms Carry251.failed
