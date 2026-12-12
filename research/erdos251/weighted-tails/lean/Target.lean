import Amplify

/-!
Select the last s primes of the earlier of two populous groups.
When its exit is within a prescribed range, either the normalized
tail reaches the target or the final height is exponentially large.
-/

noncomputable section
namespace Scales251
variable {x u : ℕ → ℝ}

theorem upper_chain (seq : Chain x u) (n k : ℕ) :
    u n ≤ x (n+k)-x n + u (n+k)/(2:ℝ)^k := by
  have a := amplify seq n k
  apply sub_le_iff_le_add'.mp
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact a

theorem front (seq : Chain x u) (n k : ℕ) :
    u (n+k) ≤ 2^k*u n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc,seq.advance,pow_succ]
    linarith only [ih,seq.ordered (Nat.le_succ (n+k))]

theorem brackets (seq : Chain x u) (n r t : ℕ) :
    x (n+r+1)-x (n+r) ≤ (2:ℝ)^(r+1)*u n ∧
    u n ≤ x (n+r)-x n+(x (n+r+1+t)-x (n+r))/2^(r+1) +
        u (n+r+1+t)/2^(r+1+t) := by
  constructor
  · have a := front seq n r
    rw [pow_succ]
    linarith only [a,seq.nonnegative (n+r+1),seq.advance (n+r)]
  · have a := upper_chain seq n r
    have b := upper_chain seq (n+r+1) t
    have mid : u (n+r)/2^r =
        (x (n+r+1)-x (n+r)+u (n+r+1))/2^(r+1) := by
      rw [seq.advance,pow_succ]
      field_simp
      ring
    rw [mid] at a
    have q := div_le_div_of_nonneg_right b (show 0 ≤ (2:ℝ)^(r+1) by positivity)
    rw [pow_add (2:ℝ) (r+1) t]
    rw [add_div,sub_div,div_div,mul_comm (2^t:ℝ)] at q
    simp only [add_div,sub_div] at a ⊢
    linarith only [a,q]

theorem target_or_large (seq : Chain x u) (n r t : ℕ) (a δ : ℝ)
    (narrow : x (n+r)-x n ≤ δ/4)
    (long : (2:ℝ)^(r+1)*(a-δ) < x (n+r+1)-x (n+r))
    (end_near : x (n+r+1+t)-x (n+r) ≤ (2:ℝ)^(r+1)*(a+δ/4)) :
    (a-δ < u n ∧ u n < a+δ) ∨ (δ/2)*2^(r+1+t) ≤ u (n+r+1+t) := by
  obtain ⟨lb,ub⟩ := brackets seq n r t
  have lo : a-δ < u n := (mul_lt_mul_iff_right₀ (by positivity : 0 < (2:ℝ)^(r+1))).mp
    (long.trans_le lb)
  have cut : (x (n+r+1+t)-x (n+r))/(2:ℝ)^(r+1) ≤ a+δ/4 := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact end_near
  rcases lt_or_ge (u n) (a+δ) with high|high
  · exact Or.inl ⟨lo,high⟩
  · right
    rw [← le_div_iff₀ (by positivity)]
    linarith only [narrow,cut,ub,high]

#print axioms Scales251.brackets
#print axioms Scales251.target_or_large
end Scales251
