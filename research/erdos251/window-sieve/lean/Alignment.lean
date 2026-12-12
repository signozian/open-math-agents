import Predictor

/-!
For any positive nondecreasing multiplier schedule, sufficiently good
integer approximations at every late binary shift force one rational value.
-/
noncomputable section
namespace Alignment251
open Remote251 Response251 Boundary251 Predictor251

def Close (x : ℝ) (d : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ z : ℤ, (d (n+1):ℝ)*|2^n*((d n:ℝ)*x)-z| ≤ 1/8

theorem glued (x : ℝ) (d : ℕ → ℕ) (pos : ∀ i, 0 < d i) (mono : Monotone d)
    (N : ℕ) (quiet : ∀ n ≥ N, Close x d n) :
    ∃ r : ℚ, x = (r:ℝ) := by
  choose z hz using fun m : ℕ => show ∃ z : ℤ,
    (d (N+m+1):ℝ)*|2^(N+m)*((d (N+m):ℝ)*x)-z| ≤ 1/8 from quiet (N+m) (by omega)
  let r : ℚ := (z 0:ℚ)/(2^N*(d N:ℚ))
  have coherent (m : ℕ) :
      2^(N+m)*((d (N+m):ℝ)*r)=(z m:ℝ) := by
    induction m with
    | zero =>
      dsimp [r]
      push_cast
      field_simp [show (d N:ℝ)≠0 by exact_mod_cast (pos N).ne']
    | succ m ih =>
      have h := hz (m+1)
      rw [← Nat.add_assoc N m 1] at h
      have right : (d (N+m):ℝ) *
          |2^(N+m+1)*((d (N+m+1):ℝ)*x)-z (m+1)| ≤ 1/8 :=
        (mul_le_mul_of_nonneg_right
          (show (d (N+m):ℝ) ≤ d (N+m+1+1) by exact_mod_cast mono (by omega))
          (abs_nonneg _)).trans h
      have left := hz m
      rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (d (N+m+1))),← abs_mul] at left
      rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (d (N+m))),← abs_mul] at right
      have u := abs_le.mp left
      have v := abs_le.mp right
      rw [pow_succ] at v
      have near : |(2:ℝ)*d (N+m+1)*z m-d (N+m)*z (m+1)| < 1 := by
        rw [abs_lt]
        constructor <;> linarith only [u.1,u.2,v.1,v.2]
      have exactZ : |(2:ℤ)*d (N+m+1)*z m-d (N+m)*z (m+1)| < 1 := by
        exact_mod_cast near
      rw [abs_lt] at exactZ
      have eq : (2:ℝ)*d (N+m+1)*z m = (d (N+m):ℝ)*z (m+1) := by
        have int : (2:ℤ)*d (N+m+1)*z m = (d (N+m):ℤ)*z (m+1) := by omega
        exact_mod_cast int
      rw [← Nat.add_assoc N m 1,pow_succ]
      apply mul_left_cancel₀ (show (d (N+m):ℝ)≠0 by exact_mod_cast (pos _).ne')
      rw [← eq,← ih]
      ring
  refine ⟨r,?_⟩
  by_contra diff
  have hp := abs_pos.mpr (sub_ne_zero.mpr diff)
  obtain ⟨m,hm⟩ := exists_nat_gt (1/|x-(r:ℝ)|)
  have lower : (1:ℝ) < (m:ℝ)*|x-(r:ℝ)| := (div_lt_iff₀ hp).mp hm
  have one (i : ℕ) : (1:ℝ) ≤ d i := by exact_mod_cast pos i
  have h := hz m
  rw [← coherent m,← mul_sub,← mul_sub,abs_mul,abs_mul,
      abs_of_pos (by positivity : 0 < (2:ℝ)^(N+m)),abs_of_nonneg (Nat.cast_nonneg _)] at h
  have index : (m:ℝ) ≤ 2^(N+m) := by
    exact_mod_cast (Nat.le_add_left m N).trans Nat.lt_two_pow_self.le
  have compare : (m:ℝ)*|x-(r:ℝ)| ≤
      d (N+m+1)*(2^(N+m)*((d (N+m):ℝ)*|x-r|)) := by
    calc
      _ ≤ (2:ℝ)^(N+m)*(1*|x-(r:ℝ)|) := by rw [one_mul]; gcongr
      _ ≤ 1*((2:ℝ)^(N+m)*((d (N+m):ℝ)*|x-r|)) := by
        rw [one_mul ((2:ℝ)^(N+m)*((d (N+m):ℝ)*|x-r|))]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (one _) (abs_nonneg _)) (by positivity)
      _ ≤ _ := by gcongr; exact one _
  linarith only [compare,h,lower]

/-- At rank n use the factorial schedule at its binary order. -/
def factor (n : ℕ) := multiplier n.log2

theorem factor_pos (n : ℕ) : 0 < factor n := positive _

theorem log_mono : Monotone Nat.log2 := by
  intro i j h
  by_cases z : i=0
  · subst i; simp
  exact (Nat.le_log2 (by omega : j≠0)).mpr ((Nat.log2_self_le z).trans h)

theorem factor_mono : Monotone factor := by
  intro i j h
  have le := log_mono (log_mono h)
  apply Nat.factorial_le
  apply Nat.le_findGreatest (P := fun t => t.factorial^2 ≤ j.log2.log2+1)
  · exact (Nat.findGreatest_le (P := fun t => t.factorial^2 ≤ i.log2.log2+1)
      (i.log2.log2+1)).trans (by omega)
  · exact (squared i.log2).trans (by omega)

theorem absorbs (m : ℕ) (hm : 0 < m) : ∃ n₀, ∀ n ≥ n₀, m ∣ factor n := by
  obtain ⟨j,hj⟩ := eventually_divides m hm
  refine ⟨2^j,fun n hn => hj _ ?_⟩
  exact (Nat.le_log2 (show n≠0 from (lt_of_lt_of_le (by positivity) hn).ne')).mpr hn

#print axioms Alignment251.glued
#print axioms Alignment251.factor_mono
#print axioms Alignment251.absorbs
end Alignment251
