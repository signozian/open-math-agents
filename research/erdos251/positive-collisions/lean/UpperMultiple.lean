import EndpointCeiling

/-!
A single small strictly positive difference from an integer
excludes all smaller denominators after the powers of two in the
denominator have been absorbed at the chosen rank.
-/
noncomputable section
namespace Collision251
open Remote251 Zero251

def UpperMultiple (i B : ℕ) : Prop :=
  ∃ a c : ℕ, 0 < (c:ℝ)-a*T i ∧ (B:ℝ)*(c-a*T i)<1

theorem UpperMultiple.detect {i B k a c H w : ℕ} (hw : word i k=w)
    (ht : T (i+k) ≤ (H:ℝ)) (h : a*(w+H)<2^k*c)
    (l : B*(2^k*c)<2^k+B*(a*w)) : UpperMultiple i B := by
  refine ⟨a,c,?_⟩
  have eq : (2:ℝ)^k*T i = (w:ℝ)+T (i+k) := by
    rw [word_tail,hw]
    push_cast
    rfl
  have top : (a:ℝ)*(w+(H:ℝ))<2^k*c := by exact_mod_cast h
  have bot : (B:ℝ)*(2^k*(c:ℝ))<2^k+B*(a*(w:ℝ)) := by exact_mod_cast l
  have p : 0 < (2:ℝ)^k := by positivity
  constructor
  · apply lt_of_mul_lt_mul_left _ p.le
    rw [mul_zero,mul_sub,mul_left_comm _ (a:ℝ),eq]
    linarith only [top,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) a)]
  · apply lt_of_mul_lt_mul_left _ p.le
    rw [mul_one,mul_left_comm _ (B:ℝ),mul_sub,mul_left_comm _ (a:ℝ),eq]
    linarith only [bot,mul_nonneg (by positivity : 0 ≤ (B:ℝ)*a) (tail_height (i+k)).1]

theorem UpperMultiple.exclude {i B e d : ℕ} (small : UpperMultiple i B)
    {u : ℤ} (hd : 0 < d) (eq : classicalTotal=(u:ℝ)/(2^e*(d:ℝ))) :
    i < e ∨ B < d := by
  by_cases r : i < e
  · exact Or.inl r
  right
  obtain ⟨a,c,p,s⟩ := small
  obtain ⟨z,t⟩ := integer_at_rank u hd (le_of_not_gt r) eq
  have dp : 0 < (d:ℝ) := by exact_mod_cast hd
  let v : ℤ := d*c-a*(z+d*Remote251.p i)
  have l : (d:ℝ)*((c:ℝ)-a*T i)=(v:ℝ) := by
    have h := (eq_div_iff dp.ne').mp t
    unfold G at h
    unfold v
    push_cast
    linear_combination -(a:ℝ)*h
  have m : 0 < (v:ℝ) := l ▸ mul_pos dp p
  have n : (1:ℝ) ≤ v := by exact_mod_cast (show 1 ≤ v from (by exact_mod_cast m : 0 < v))
  have full : (B:ℝ)<d := lt_of_mul_lt_mul_right (s.trans_le (n.trans_eq l.symm)) p.le
  exact_mod_cast full

end Collision251
#print axioms Collision251.UpperMultiple.detect
#print axioms Collision251.UpperMultiple.exclude
