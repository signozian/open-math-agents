import PositivePoint

/-!
A critical error strictly larger than the minimum positive residue
has a common maximizing index on its oriented side. This index is
farther than twice the critical denominator.
-/
noncomputable section
namespace Return251
open Finset Principal251
open Classical

variable {x r : ℝ} {p : ℤ} {s q n : ℕ} {a : ℚ}

theorem Critical.early (g : Critical x r p q) (e : x=a) (w : n < a.den)
    (t : strictHit x r n) : n+q < a.den := by
  obtain ⟨z,b⟩ := t
  have h : strictHit x r (a.den-n) := by
    refine ⟨a.num-z,?_⟩
    rw [Nat.cast_sub w.le,Int.cast_sub,sub_mul,cleared e,
      show (a.num:ℝ)-n*x-(a.num-z) = -((n:ℝ)*x-z) by ring,abs_neg]
    exact b
  have v := g.late (Nat.sub_pos_of_lt w) h
  omega

theorem FareyTime.far (u : FareyTime a s) (e : x=a) (g : Critical x r p q)
    (b : 1/(a.den:ℝ) < r) : 1 < (s:ℝ)*r ∧ 2*q < s ∧ s+q < a.den := by
  obtain ⟨z,v⟩ := u.unit_error e
  have y : 0 < (a.den:ℝ) := by exact_mod_cast a.den_pos
  have h : strictHit x r s := ⟨z,by rw [v,abs_of_pos (by positivity)];exact b⟩
  have l := g.late u.1 h
  have k := g.shear s z
  rw [Int.cast_natCast,v] at k
  have t := (mul_lt_mul_of_pos_left b (by exact_mod_cast g.pos : (0:ℝ)<q)).trans
    (mul_lt_mul_of_pos_right (by exact_mod_cast l : (q:ℝ)<s) g.active)
  have j : (0:ℝ) < line p q s z := by linarith only [k,t]
  have m : (1:ℝ) ≤ line p q s z := by
    exact_mod_cast (show (1:ℤ) ≤ line p q s z from (by exact_mod_cast j : (0:ℤ)<line p q s z))
  have i : (1:ℝ) < s*r := by
    have f : (0:ℝ) < q := by exact_mod_cast g.pos
    linarith only [k,m,show (0:ℝ)<q*(1/(a.den:ℝ)) by positivity]
  have v' := lt_of_mul_lt_mul_right (g.narrow.trans i) g.active.le
  exact ⟨i,by exact_mod_cast v',g.early e u.2.1 h⟩

end Return251
#print axioms Return251.Critical.early
#print axioms Return251.FareyTime.far
