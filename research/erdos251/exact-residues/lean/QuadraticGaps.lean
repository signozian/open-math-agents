import PairPeriod

/-!
Overlapping approximation ranges force precisely the same rational
number. Following any unbounded chain therefore settles the real value.
-/
noncomputable section
namespace Peak251
open Remote251 Zero251 Filter

def Gaps (P : ℕ → Prop) : Prop :=
  ∀ N : ℕ, ∃ a ≥ N, ∀ b : ℕ, a < b → 6*b ≤ a^2 → ¬P b

theorem no_chain {a : ℕ} {z : ℤ} (hd : 0 < a)
    (irr : Irrational classicalTotal)
    (many : ∀ n : ℕ, ∃ b ≥ n, ∃ w : ℤ, Close b w ∧
      (factor b:ℝ)*z = (factor a:ℝ)*w) : False := by
  have pos := factor_pos hd
  have nz : (factor a:ℝ)*classicalTotal ≠ z := (irr.natCast_mul pos.ne').ne_int z
  let t := |(factor a:ℝ)*classicalTotal-z|
  have h : 0 < t := abs_pos.mpr (sub_ne_zero.mpr nz)
  obtain ⟨n,hn⟩ := exists_nat_gt (2*factor a/t)
  obtain ⟨b,hb,w,e,g⟩ := many (n+1)
  have bp : (1:ℝ) ≤ factor b := by exact_mod_cast (factor_pos (by omega : 0 < b))
  have j : (factor b:ℝ)*t = (factor a:ℝ)*|(factor b:ℝ)*classicalTotal-w| := by
    have f : (factor b:ℝ)*(factor a*classicalTotal-z) =
        factor a*(factor b*classicalTotal-w) := by linarith only [g]
    simpa only [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (factor b)),
      abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (factor a))] using congrArg abs f
  have t₁ := mul_le_mul_of_nonneg_right bp h.le
  rw [one_mul,j] at t₁
  have len : (n:ℝ) ≤ 2^(b^2) := by
    have := Nat.lt_two_pow_self (n:=b^2)
    exact_mod_cast (show n ≤ 2^(b^2) by nlinarith)
  have y := mul_le_mul len t₁ h.le (by positivity)
  have x := mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) (factor a))
  rw [div_lt_iff₀ h] at hn
  linarith only [x,y,hn]

theorem irrational_gaps (irr : Irrational classicalTotal) : Gaps Signal := by
  by_contra! dense
  unfold Gaps at dense
  push Not at dense
  obtain ⟨N,dense⟩ := dense
  obtain ⟨k,g⟩ := eventually_atTop.1 close_of_signal
  obtain ⟨a,l,_,z,_,s⟩ := dense (N+k+10) (by omega)
  have start := g a (by omega) z s
  apply no_chain (by omega : 0 < a) (z:=z) irr
  intro n
  have follow (t : ℕ) : ∃ b ≥ a+t, ∃ w : ℤ, Close b w ∧
      (factor b:ℝ)*z = (factor a:ℝ)*w := by
    induction t with
    | zero => exact ⟨a,le_rfl,z,start,rfl⟩
    | succ t ih =>
      obtain ⟨b,hb,w,h,e⟩ := ih
      obtain ⟨c,u,v,x,_,r⟩ := dense b (by omega)
      have p := g c (by omega) x r
      have f := locked h p (by omega) (by nlinarith)
      refine ⟨c,by omega,x,p,?_⟩
      apply mul_left_cancel₀ (by exact_mod_cast (factor_pos (by omega : 0 < b)).ne' :
        (factor b:ℝ) ≠ 0)
      linear_combination (factor c:ℝ)*e + (factor a:ℝ)*f
  obtain ⟨b,hb,t⟩ := follow n
  exact ⟨b,by omega,t⟩

end Peak251
#print axioms Peak251.no_chain
#print axioms Peak251.irrational_gaps
