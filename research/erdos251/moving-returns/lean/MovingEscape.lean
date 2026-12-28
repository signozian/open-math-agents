import SwitchLimit

/-!
A sharp distinction between rational steps and irrational steps
for a moving height. No regularity beyond monotone growth of the
height is required. The constant itself is a lower bound.
-/
noncomputable section
namespace Parity251
open Finset
open Classical

def Avoid (x : ℝ) (H : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ q : ℕ, 0 < q → q ≤ H n → ∀ a : ℤ,
    22 ≤ 49*(H (n+5):ℝ)*|(q:ℝ)*(2^n*x)-a|

def Grows (H : ℕ → ℕ) : Prop := ∀ k : ℕ, ∃ n, k ≤ H n

variable {x : ℝ} {H : ℕ → ℕ} {n : ℕ}

theorem failure (z : ¬ Avoid x H n) :
    ∃ p : Point, p.q ≤ H n ∧ 49*(H (n+5):ℝ)*p.err (2^n*x)<22 := by
  unfold Avoid at z
  push Not at z
  obtain ⟨q,h,t,a,u⟩ := z
  obtain ⟨p,l,f⟩ := Point.reduce a (by exact_mod_cast h : (0:ℤ) < q) (2^n*x)
  rw [Int.cast_natCast] at f
  exact ⟨p,l.trans (by exact_mod_cast t),
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left f (by positivity)) u⟩

theorem orbit_irrational (e : Irrational x) (i : ℕ) : Irrational (2^i*x) := by
  simpa using e.natCast_mul (by positivity : (2:ℕ)^i ≠ 0)

theorem infinitely_often (e : Irrational x) (h : Monotone H) (g : Grows H) (m : ℕ) :
    ∃ n, m ≤ n ∧ Avoid x H n := by
  by_contra! f
  choose p a v using fun i : ℕ => failure (f (m+i) (by omega))
  refine Trace.impossible {
    H := fun i => (H (m+i) : ℤ)
    mono := fun i j b => Int.ofNat_le.mpr (h (by omega))
    large := ?_
    y := fun i => 2^(m+i)*x
    step := ?_
    point := p
    cap := a
    budget := ?_
    away := ?_
  }
  · intro k
    obtain ⟨i,b⟩ := g k.toNat
    have t := b.trans (h (show i ≤ m+i by omega))
    exact ⟨i,by omega⟩
  · intro i
    rw [← Nat.add_assoc,pow_succ]
    ring
  · intro i
    rw [Int.cast_natCast,← Nat.add_assoc]
    exact v i
  · intro i u
    exact Point.exact (p:=p i) (abs_eq_zero.mpr u) (orbit_irrational e (m+i))

theorem rational_zero (a : ℚ) (n : ℕ) :
    (a.den:ℝ)*(2^n*(a:ℝ))=(((2:ℤ)^n*a.num:ℤ):ℝ) := by
  have h : (0:ℝ) < a.den := by exact_mod_cast a.den_pos
  rw [Rat.cast_def]
  push_cast
  field_simp

theorem moving_iff (x : ℝ) (h : Monotone H) (g : Grows H) :
    Irrational x ↔ ∀ m : ℕ, ∃ n, m ≤ n ∧ Avoid x H n := by
  refine ⟨fun e => infinitely_often e h g,?_⟩
  intro v
  by_contra! z
  obtain ⟨a,rfl⟩ := exists_rat_of_not_irrational z
  obtain ⟨m,t⟩ := g a.den
  obtain ⟨i,w,p⟩ := v m
  have b := p a.den a.den_pos (t.trans (h w)) (2^i*a.num)
  rw [rational_zero,sub_self,abs_zero,mul_zero] at b
  norm_num at b

end Parity251
#print axioms Parity251.failure
#print axioms Parity251.orbit_irrational
#print axioms Parity251.infinitely_often
#print axioms Parity251.rational_zero
#print axioms Parity251.moving_iff
