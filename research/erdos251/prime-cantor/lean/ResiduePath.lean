import Mathlib.Tactic

/-!
The denominator of a rational sum only has to be paid once per block.
Each additional gap is determined by two consecutive quotients and
the starting residue, with no further residue choices.
-/
namespace Exit251

def phase (B d r : ℕ) : ℕ → ℕ
  | 0 => r
  | k+1 => (B * phase B d r k) % d

def Path (B d k : ℕ) (u a : ℕ → ℕ) : Prop :=
  ∀ i < k, u (i+1) + d*a i = B * u i

variable {B d k : ℕ} {u v a b : ℕ → ℕ}

theorem split_step (x y t : ℕ) (hd : 0 < d) (st : y+d*t=B*x) :
    y%d = (B*(x%d))%d ∧ y/d+t = B*(x/d)+(B*(x%d))/d := by
  have e : y+d*t = d*(B*(x/d)) + B*(x%d) := by
    rw [st,mul_left_comm,← mul_add,Nat.div_add_mod]
  constructor
  · have h := congrArg (fun m => m%d) e
    rw [Nat.add_mul_mod_self_left,add_comm (d*_),
      Nat.add_mul_mod_self_left] at h
    exact h
  · have h := congrArg (fun m => m/d) e
    rw [Nat.add_mul_div_left _ _ hd,Nat.mul_add_div hd] at h
    exact h

theorem Path.residue (h : Path B d k u a) (hd : 0 < d) (i : ℕ) (hi : i ≤ k) :
    u i % d = phase B d (u 0 % d) i := by
  induction i with
  | zero => rfl
  | succ j ih =>
    rw [phase,← ih (by omega)]
    exact (split_step _ _ _ hd (h j hi)).1

theorem Path.read (h : Path B d k u a) (hd : 0 < d) (i : ℕ) (hi : i < k) :
    u (i+1)/d + a i = B*(u i/d) + (B*phase B d (u 0%d) i)/d := by
  rw [← h.residue hd i hi.le]
  exact (split_step _ _ _ hd (h i hi)).2

theorem same_gaps (hd : 0 < d) (h : Path B d k u a) (t : Path B d k v b)
    (initial : u 0 % d = v 0 % d)
    (same : ∀ i < k+1, u i / d = v i / d) :
    ∀ i < k, a i = b i := by
  intro i hi
  have e := h.read hd i hi
  rw [initial,same i (by omega),same (i+1) (by omega),← t.read hd i hi] at e
  exact Nat.add_left_cancel e

end Exit251
#print axioms Exit251.split_step
#print axioms Exit251.Path.read
#print axioms Exit251.same_gaps
