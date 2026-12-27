import BinaryNeighbors

/-!
Let both ranks advance together until a positive distance reaches
the reciprocal of the current scale. Its orientation stays fixed.
-/
noncomputable section
namespace Collision251
open Filter

def StableScale (H : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → 1 ≤ H n ∧ H (n+1) ≤ 2*H n

theorem crosses {H : ℕ → ℝ} (g : StableScale H) {m : ℕ} (p : 0 < m)
    {δ : ℝ} (l : 0 < δ) (sm : H m*δ ≤ 4) :
    ∃ t : ℕ, 1 ≤ H (m+t)*((2:ℝ)^t*δ) ∧ H (m+t)*(2^t*δ) ≤ 4 := by
  classical
  obtain ⟨N,b⟩ := exists_nat_gt (1/δ)
  have big : ∃ t : ℕ, 1 ≤ H (m+t)*((2:ℝ)^t*δ) := by
    refine ⟨N,?_⟩
    rw [div_lt_iff₀ l] at b
    have w : (N:ℝ) < 2^N := by exact_mod_cast Nat.lt_two_pow_self (n:=N)
    have c := (g (m+N) (by omega)).1
    have z := mul_le_mul c (mul_le_mul_of_nonneg_right w.le l.le)
      (by positivity) (by linarith)
    linarith only [z,b]
  let t := Nat.find big
  refine ⟨t,Nat.find_spec big,?_⟩
  by_cases h : t=0
  · simpa only [h,pow_zero,one_mul,Nat.add_zero] using sm
  have less : H (m+(t-1))*((2:ℝ)^(t-1)*δ) < 1 :=
    lt_of_not_ge (Nat.find_min big (show t-1 < t by omega))
  have u := (g (m+(t-1)) (by omega)).2
  have d := mul_le_mul_of_nonneg_right u (by positivity : (0:ℝ) ≤ 2^(t-1)*δ)
  rw [show m+(t-1)+1=m+t by omega] at d
  have e : (2:ℝ)^t = 2^(t-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  rw [e]
  linarith only [d,less]

theorem translate (x : ℝ) (i j t : ℕ) (z : ℤ) :
    diff x (i+t) (j+t) (2^t*z) = 2^t*diff x i j z := by
  unfold diff
  push_cast
  rw [pow_add,pow_add]
  ring

theorem linear : StableScale (fun n => (n:ℝ)) := by
  intro n h
  have v : (1:ℝ) ≤ n := by exact_mod_cast h
  push_cast
  exact ⟨v,by linarith⟩

end Collision251
#print axioms Collision251.crosses
#print axioms Collision251.translate
#print axioms Collision251.linear
