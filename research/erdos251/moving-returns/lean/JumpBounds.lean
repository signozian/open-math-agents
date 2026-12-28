import MovingTrace

/-!
At a change, neither the old denominator nor the new error
can be smaller than a fixed fraction of the local scale.
-/
noncomputable section
namespace Parity251
open Finset
open Classical

namespace Trace
variable {T : Trace} {n m : ℕ}

theorem inject (a : T.jump n) : 5 < 49*(T.Q n:ℝ)*T.D (n+1) := by
  linarith only [T.balance n a,T.ratio (show n+1 ≤ n+5 by omega)]

theorem old_large (a : T.jump n) : 5*T.H n < 22*T.Q n := by
  have p := T.dpos (n+1)
  have r : 5*(T.H n:ℝ) < 22*T.Q n := by
    apply (mul_lt_mul_iff_left₀ p).mp
    linarith only [inject a,T.cost (show n ≤ (n+1)+5 by omega)]
  exact_mod_cast r

theorem new_large (a : T.jump n) :
    5 < 49*(T.H (n+1):ℝ)*T.D (n+1) := by
  have v : (T.Q n:ℝ) ≤ T.H (n+1) := by
    exact_mod_cast (T.cap n).trans (T.mono (Nat.le_succ _))
  exact (inject a).trans_le (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left v (by norm_num)) (T.dpos _).le)

theorem odd_old (a : T.jump n) : Odd (T.Q n) := by
  apply Int.not_even_iff_odd.mp
  intro f
  have u : Even ((T.point n).det (T.point (n+1))) := by
    unfold Point.det
    exact (f.mul_right _).sub ((even_two.mul_right _).mul_right _)
  rw [Int.even_iff] at u
  rcases T.sign n a with ⟨l,_⟩|⟨l,_⟩ <;> omega

theorem move (h : ¬ T.jump n) : T.D n ≤ T.D (n+1) := by
  change |T.E n| ≤ |T.E (n+1)|
  rcases T.flat n h with ⟨_,_,f⟩|⟨_,_,f⟩
  · rw [f,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [abs_nonneg (T.E n)]
  · rw [f]

theorem eventually_small (T : Trace) (n : ℕ) {c : ℝ} (h : 0<c) :
    ∃ m, n ≤ m ∧ ∀ i : ℕ, m ≤ i → T.D i < c := by
  obtain ⟨k,g⟩ := exists_int_gt (22/(49*c))
  obtain ⟨j,b⟩ := T.large k
  refine ⟨max n j,le_max_left _ _,?_⟩
  intro i u
  have r : (22:ℝ) < T.H i*(49*c) := by
    apply (div_lt_iff₀ (by positivity : (0:ℝ)<49*c)).mp
    exact g.trans_le (Int.cast_le.mpr (b.trans (T.mono (by omega))))
  apply (mul_lt_mul_iff_right₀ (show (0:ℝ)<T.H i by exact_mod_cast T.hpos i)).mp
  linarith only [r,T.cost (show i ≤ i+5 by omega)]

theorem more (T : Trace) (n : ℕ) : ∃ m, n ≤ m ∧ T.jump m := by
  by_contra! h
  obtain ⟨m,b,g⟩ := T.eventually_small n (T.dpos n)
  have f : T.D n ≤ T.D m := by
    clear g
    induction m,b using Nat.le_induction with
    | base => exact le_rfl
    | succ k u ih => exact ih.trans (move (h k u))
  exact (g m le_rfl).not_ge f

end Trace

end Parity251
#print axioms Parity251.Trace.inject
#print axioms Parity251.Trace.old_large
#print axioms Parity251.Trace.new_large
#print axioms Parity251.Trace.odd_old
#print axioms Parity251.Trace.move
#print axioms Parity251.Trace.eventually_small
#print axioms Parity251.Trace.more
