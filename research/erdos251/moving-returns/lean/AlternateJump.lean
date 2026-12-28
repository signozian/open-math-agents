import FlatInterval

/-!
The determinant signs alternate between consecutive changes.
Cancelling them gives an odd integer coefficient for the next denominator.
-/
noncomputable section
namespace Parity251
open Finset
open Classical

namespace Trace

variable {T : Trace} {i j : ℕ} {b c : ℤ}

theorem alternate (u : T.jump i) (v : T.jump j)
    (z : T.E j = (c:ℝ)*T.E (i+1)) (t : 0<c) :
    (T.point i).det (T.point (i+1)) + (T.point j).det (T.point (j+1)) = 0 := by
  have w : (0:ℝ)<c := by exact_mod_cast t
  unfold Trace.E at z
  rcases T.sign i u with ⟨h,_,d⟩|⟨h,_,d⟩ <;>
    rcases T.sign j v with ⟨k,e,_⟩|⟨k,e,_⟩
  · rw [z] at e
    exact (e.not_ge (mul_neg_of_pos_of_neg w d).le).elim
  · omega
  · omega
  · rw [z] at e
    exact (e.not_ge (mul_pos w d).le).elim

theorem coefficient (u : T.jump i) (v : T.jump j)
    (z : T.E j = (c:ℝ)*T.E (i+1)) (t : 0<c)
    (g : T.Q (i+1) = b*T.Q j) (f : T.A j=c*T.A (i+1)) :
    ∃ a : ℤ, Odd a ∧ 2*c*T.Q (j+1)=T.Q i + a*T.Q j := by
  have h := alternate u v z t
  change T.Q i*T.A (i+1)-2*T.Q (i+1)*T.A i +
    (T.Q j*T.A (j+1)-2*T.Q (j+1)*T.A j)=0 at h
  rw [f,g] at h
  have a : IsCoprime (T.Q j) (T.A j) := (T.point j).red.symm
  rw [f] at a
  have l : T.Q j ∣ 2*c*T.Q (j+1)-T.Q i := by
    apply a.of_mul_right_right.dvd_of_dvd_mul_left
    exact ⟨T.A (j+1) - 2*b*T.A i,by linarith only [h]⟩
  obtain ⟨k,m⟩ := l
  refine ⟨k,?_,by rw [mul_comm k];omega⟩
  apply Int.not_even_iff_odd.mp
  intro r
  have w : Even (T.Q j*k) := r.mul_left _
  have y : Even (2*c*T.Q (j+1)) := (even_two.mul_right _).mul_right _
  have e : Even (T.Q i) := by
    rw [← sub_sub_cancel (2*c*T.Q (j+1)) (T.Q i),m]
    exact y.sub w
  exact (Int.not_even_iff_odd.mpr (odd_old u)) e

end Trace

end Parity251
#print axioms Parity251.Trace.alternate
#print axioms Parity251.Trace.coefficient
