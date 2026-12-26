import ExactCollapse

/-!
For each fixed positive length decrease the replacement is smaller
than the first replaced prime, and returns arbitrarily close to it in
relative size. This only needs the polynomial upper bound.
-/
noncomputable section
namespace Info251
open Remote251 Zero251 Filter Finset

theorem slow_step (h N : ℕ) {ε : ℝ} (e : 0 < ε) :
    ∃ i ≥ N, T (i+1+h) < (1+ε)*T i := by
  by_contra! fast
  have grow (n : ℕ) : (1+ε)^n*T N ≤ T (N+n*(h+1)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_assoc,show N+(n+1)*(h+1) = N+n*(h+1)+1+h by ring]
      exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans (fast _ (by omega))
  let C : ℝ := 100*((N:ℝ)+h+3)^2
  have t : Tendsto (fun n : ℕ => C*((n:ℝ)^2/(1+ε)^n)) atTop (nhds 0) := by
    have lim := tendsto_pow_const_div_const_pow_of_one_lt 2 (show (1:ℝ) < 1+ε by linarith)
    simpa only [mul_zero] using lim.const_mul C
  have pos : 0 < T N := by
    have g := G_pos N
    rw [G] at g
    linarith [Nat.cast_nonneg (α:=ℝ) (p N)]
  obtain ⟨n,n₀,n₁⟩ := ((eventually_ge_atTop 1).and (t.eventually_lt_const pos)).exists
  have z : T (N+n*(h+1)) ≤ C*(n:ℝ)^2 := by
    apply le_trans (tail_height _).2
    unfold C
    push_cast
    rw [mul_assoc,← mul_pow]
    have r : (1:ℝ) ≤ n := by exact_mod_cast n₀
    gcongr
    nlinarith [Nat.cast_nonneg (α:=ℝ) N]
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),mul_comm (T N)] at n₁
  exact n₁.not_ge ((grow n).trans z)

theorem close_return (h N : ℕ) (hp : 0 < h) {ε : ℝ} (e : 0 < ε) (u : ε ≤ 1) :
    ∃ i ≥ N, (1-ε)*p i < collapse i h ∧ collapse i h < p i := by
  obtain ⟨i,hN,hs⟩ := slow_step h N e
  have pt : (p i:ℝ) ≤ T i := sub_nonneg.mp (G_nonneg i)
  have q := mul_le_mul_of_nonneg_left pt (sub_nonneg.mpr u)
  refine ⟨i,hN,?_,?_⟩
  · rw [collapse]
    linarith only [hs,q]
  · rw [collapse_steps]
    exact sub_lt_self _ (sum_pos (fun _ _ => G_pos _) (nonempty_range_iff.mpr hp.ne'))

end Info251
#print axioms Info251.slow_step
#print axioms Info251.close_return
