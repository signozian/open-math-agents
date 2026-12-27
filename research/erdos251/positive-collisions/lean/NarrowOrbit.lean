import LateInterval

/-!
A scaled interval with explicit constants. Choosing the starting
ranks in a short subinterval gives the close-rank requirement.
-/
noncomputable section
namespace Collision251

def Narrow (x : ℝ) (n : ℕ) : Prop :=
  ∃ i j : ℕ, CloseRanks n i j ∧ ∃ z : ℤ,
    256 ≤ (n:ℝ)*diff x i j z ∧ (n:ℝ)*diff x i j z ≤ 520

theorem amplify {m : ℕ} (p : 100 ≤ m) {δ : ℝ} (l : 0 < δ)
    (sm : (m:ℝ)*δ ≤ 101) :
    ∃ t : ℕ, 256 ≤ ((m+t:ℕ):ℝ)*(2^t*δ) ∧ ((m+t:ℕ):ℝ)*(2^t*δ) ≤ 520 := by
  classical
  obtain ⟨N,b⟩ := exists_nat_gt (256/δ)
  have big : ∃ t : ℕ, 256 ≤ ((m+t:ℕ):ℝ)*(2^t*δ) := by
    refine ⟨N,?_⟩
    rw [div_lt_iff₀ l] at b
    have w : (N:ℝ) < 2^N := by exact_mod_cast Nat.lt_two_pow_self (n:=N)
    have c : (1:ℝ) ≤ ((m+N:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ m+N by omega)
    have z := mul_le_mul c (mul_le_mul_of_nonneg_right w.le l.le)
      (by positivity) (by positivity)
    linarith only [z,b]
  let t := Nat.find big
  refine ⟨t,Nat.find_spec big,?_⟩
  have h : t ≠ 0 := by
    intro e
    have c : 256 ≤ ((m+t:ℕ):ℝ)*(2^t*δ) := Nat.find_spec big
    rw [e,pow_zero,one_mul,Nat.add_zero] at c
    linarith
  have less : ((m+(t-1):ℕ):ℝ)*((2:ℝ)^(t-1)*δ) < 256 :=
    lt_of_not_ge (Nat.find_min big (show t-1 < t by omega))
  have u : 100*((m+t:ℕ):ℝ) ≤ 101*((m+(t-1):ℕ):ℝ) := by
    exact_mod_cast (show 100*(m+t) ≤ 101*(m+(t-1)) by omega)
  have d := mul_le_mul_of_nonneg_right u (by positivity : (0:ℝ) ≤ 2^(t-1)*δ)
  rw [show (2:ℝ)^t = 2^(t-1)*2 by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
  linarith only [d,less]

theorem narrow_visits {x : ℝ} (irr : Irrational x) : Cofinal (Narrow x) := by
  intro N
  let m := N+1
  have p : 0 < m := by unfold m; omega
  obtain ⟨i,j,li,ui,lj,uj,ne,z,a,b⟩ := close_pair irr p (100*m)
  let d := max i j
  have dp : 100 ≤ d := by unfold d; omega
  have v : (d:ℝ) ≤ 101*m := by exact_mod_cast (show d ≤ 101*m by unfold d; omega)
  have k := mul_le_mul_of_nonneg_right v a.le
  have u : (d:ℝ)*diff x i j z ≤ 101 := by linarith only [k,b]
  obtain ⟨t,g,h⟩ := amplify dp a u
  refine ⟨d+t,by unfold d; omega,i+t,j+t,?_,2^t*z,?_⟩
  · unfold d
    constructor <;> omega
  · rw [translate]
    exact ⟨g,h⟩

end Collision251
#print axioms Collision251.amplify
#print axioms Collision251.narrow_visits
