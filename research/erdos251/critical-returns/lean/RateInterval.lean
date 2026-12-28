import FactorFloor

/-!
For a reflected upper approximant the prime word determines a
small interval for the infinite supremum. Its lower end comes
from one long finite segment, and its upper end covers every length.
-/
noncomputable section
namespace Return251
open Finset Principal251
open Classical

variable {x r : ℝ} {p : ℤ} {C B W H Q q M T : ℕ} {v : Col}

theorem low_reflect (s : LowPrice x C B) : LowPrice (-x) C B := by
  intro n l k z
  have w := s n l k (-z)
  rw [Int.cast_neg] at w
  rw [show (n:ℝ)*-x-z = -((n:ℝ)*x- -(z:ℝ)) by ring,abs_neg]
  exact w

theorem best_reflect (x r : ℝ) : bestOpen (-x) r = bestOpen x r := by
  unfold bestOpen
  have a : rates (-x) r = rates x r := by
    ext y
    simp only [rates,Set.mem_ofPred_eq,reflect_open]
  rw [a]

theorem supremum_interval (g : Critical (-x) r p q) (s : LowPrice x C B)
    (m : 0 < M) (w : M+q ≤ B) :
    2*r-2/M < bestOpen x r ∧ bestOpen x r ≤ 2*r := by
  have l := (g.sandwich (low_reflect s) m w).1
  rw [← best_reflect]
  exact ⟨l.trans_le (g.least.1 ⟨M,m,rfl⟩),g.ceiling⟩

theorem boxed_rate (g : Critical (-x) (deficit x v) (-(v.1:ℤ)) v.2)
    (f : Box x W H Q) (s : LowPrice x C B) (m : 0 < M) (w : M+v.2 ≤ B)
    (y : Q=M*T) (n : v.2*(W+H)+T ≤ Q*v.1) :
    2*((Q*v.1-(v.2*(W+H)+T):ℕ):ℝ) < Q*bestOpen x (deficit x v) ∧
    (Q:ℝ)*bestOpen x (deficit x v) ≤ 2*((Q*v.1-v.2*W:ℕ):ℝ) := by
  obtain ⟨l,t⟩ := supremum_interval g s m w
  have k : v.2*W ≤ Q*v.1 := by
    have a := Nat.mul_le_mul_left v.2 (Nat.le_add_right W H)
    omega
  rw [Nat.cast_sub n,Nat.cast_sub k]
  push_cast
  have a : (0:ℝ)<Q := Nat.cast_pos.mpr f.1
  have d : (Q:ℝ)*(2/M)=2*T := by
    have p := m
    rw [y,Nat.cast_mul]
    field_simp
  have u := mul_le_mul_of_nonneg_left f.2.1 (Nat.cast_nonneg (α:=ℝ) v.2)
  have z := mul_le_mul_of_nonneg_left f.2.2 (Nat.cast_nonneg (α:=ℝ) v.2)
  have t₁ := mul_lt_mul_of_pos_left l a
  have t₂ := mul_le_mul_of_nonneg_left t a.le
  unfold deficit at t₁ t₂ ⊢
  constructor <;> linarith only [u,z,d,t₁,t₂]

end Return251
#print axioms Return251.low_reflect
#print axioms Return251.best_reflect
#print axioms Return251.supremum_interval
#print axioms Return251.boxed_rate
