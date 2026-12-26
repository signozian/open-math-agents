import RunInequality

/-!
Two rational series with infinitely many omissions have a strict
tail separation at every prefix, including prefixes ending after
a long unedited segment.
-/
noncomputable section
namespace Erase251
open Finset Remote251 Thin251

def Endless (s : Schedule) := ∀ N, ∃ j, N ≤ j ∧ j ∉ Set.range s.index

theorem strict_cut (s : Schedule) (h : Endless s) (N : ℕ) :
    T N < walk (mask s N) (s.tail 0) N := by
  obtain ⟨j,jn,miss⟩ := h N
  have last := actual_walk s (j+1)
  have val : Valid (mask s (j+1)) (s.tail 0) (j+1) :=
    ⟨inside s (j+1),last.1⟩
  have atj := val.positive ((dropped (by omega : j < j+1)).mpr miss)
  have e : excess (mask s N) (s.tail 0) N = excess (mask s (j+1)) (s.tail 0) N := by
    apply same_input
    exact fun i l => (dropped l).trans (dropped (by omega : i < j+1)).symm
  have p := positive_before (A := mask s (j+1)) (x := s.tail 0)
    (N := j) (sub_pos.mp atj) jn
  exact sub_pos.mp (e.symm ▸ p : 0 < excess (mask s N) (s.tail 0) N)

theorem dual_finite (s : Schedule) (h : Endless s) {d : ℕ} {a b : ℤ}
    (hd : 0 < d) (hx : (d:ℝ)*s.tail 0 = (a:ℝ)) (hs : (d:ℝ)*classicalTotal = (b:ℝ))
    (N r : ℕ) :
    ((N:ℝ)+1)*2^r ≤ (((mask s N).card:ℝ)+1)*r*2^r + (mask s N).card +
      3*d*allowance N := by
  have p := joint_cost r hd hx hs (inside s N) (strict_cut s h N)
  exact p.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (actual_walk s N).2
    (by positivity)))

theorem common_den {x y : ℝ} (hx : ¬Irrational x) (hy : ¬Irrational y) :
    ∃ d : ℕ, 0 < d ∧ ∃ a b : ℤ, (d:ℝ)*x = a ∧ (d:ℝ)*y = b := by
  obtain ⟨p,hp⟩ := exists_rat_of_not_irrational hx
  obtain ⟨q,hq⟩ := exists_rat_of_not_irrational hy
  have pa : (0:ℝ) < p.den := by exact_mod_cast p.den_pos
  have qa : (0:ℝ) < q.den := by exact_mod_cast q.den_pos
  refine ⟨p.den*q.den, Nat.mul_pos p.den_pos q.den_pos,
    p.num*q.den, q.num*p.den, ?_, ?_⟩
  · rw [hp,Rat.cast_def]
    push_cast
    field_simp
  · rw [hq,Rat.cast_def]
    push_cast
    field_simp

end Erase251
#print axioms Erase251.strict_cut
#print axioms Erase251.dual_finite
#print axioms Erase251.common_den
