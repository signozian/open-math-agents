import GuardedGap

/-!
Transfer the unbounded departure to exact integer inequalities.
On a rational branch the true zero at the full denominator
contradicts the finite test once the height admits that denominator.
-/
noncomputable section
namespace Parity251
open Finset
open Classical

open Remote251

variable {n M B R k q : ℕ} {a : ℤ}

theorem separated_clear (d : Separated (G (n+1)) M B) (f : Guard n M B R k) :
    Clear n M B R k := by
  apply clear_real.mpr
  intro b u v z
  have y := mul_le_mul_of_nonneg_right (d b u v z)
    (by positivity : (0:ℝ) ≤ R*2^k)
  have h := (abs_lt.mp (off_by_tail f v z)).2
  linarith only [y,h]

theorem clear_no_zero (t : Clear n M B R k) (f : Guard n M B R k) (e : 0 < R)
    (h : 0 < q) (w : q ≤ M) (a : ℤ) : (q:ℝ)*G (n+1) ≠ a := by
  intro z
  have u := (abs_lt.mp (off_by_tail f w a)).1
  rw [z,sub_self,abs_zero,mul_zero] at u
  have g := clear_real.mp t q h w a
  have m : (1:ℝ) ≤ R := by exact_mod_cast e
  have p : (0:ℝ)<2^k := by positivity
  linarith only [g,u,mul_le_mul_of_nonneg_right m p.le,p]

theorem absence (t : Clear n M B R k) (f : Guard n M B R k) (e : 0 < R)
    (h : 0 < q) (w : q ≤ M) (a : ℤ) :
    (q:ℝ)*(2^n*total) ≠ a := by
  intro z
  apply clear_no_zero t f e h w (a-q*((pre (n+1):ℤ)+p (n+1)))
  rw [gap_phase,mul_sub,z]
  push_cast
  ring

theorem pinned_finite {H R : ℕ → ℕ} (h : Monotone H) (g : Grows H)
    (p : ∀ i, 0 < R i) :
    (type_of% @Erdos251.erdos_251) ↔
      ∀ m : ℕ, ∃ n, m ≤ n ∧ Clear n (H n) (H (n+5)) (R n)
        (length n (H (n+5)) (R n)) := by
  constructor
  · intro f m
    obtain ⟨n,t,y⟩ := (pinned_escape h g).mp f m
    exact ⟨n,t,separated_clear y (guard_length (h (by omega)))⟩
  intro v
  change Irrational total
  by_contra! f
  obtain ⟨a,e⟩ := exists_rat_of_not_irrational f
  obtain ⟨j,w⟩ := g a.den
  obtain ⟨n,u,b⟩ := v j
  have r := absence b (guard_length (h (by omega))) (p n)
    a.den_pos (w.trans (h u)) (2^n*a.num)
  rw [e] at r
  exact r (rational_zero a n)

theorem linear_test : (type_of% @Erdos251.erdos_251) ↔
    ∀ m : ℕ, ∃ n, m ≤ n ∧ Clear n (n+1) (n+5+1) (n+1) (length n (n+5+1) (n+1)) :=
  pinned_finite (H:=fun i => i+1) (R:=fun i => i+1)
    (fun _ _ h => Nat.succ_le_succ h) (fun i => ⟨i,Nat.le_succ i⟩) (fun _ => by omega)

end Parity251
#print axioms Parity251.separated_clear
#print axioms Parity251.clear_no_zero
#print axioms Parity251.absence
#print axioms Parity251.pinned_finite
#print axioms Parity251.linear_test
