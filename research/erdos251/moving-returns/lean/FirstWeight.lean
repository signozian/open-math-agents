import JumpSequence

/-!
The weight 2r+q must already be large before any eventual increase.
Its lower bound excludes two consecutive denominator halvings.
-/
noncomputable section
namespace Parity251
open Finset
open Classical

namespace Stream
variable (s : Stream) (i : ℕ)

def W := 2*s.r i + s.q i

theorem height : 0 < s.H i := (s.qpos i).trans_le (s.hq i)

theorem residual (f : s.b i ≤ 2 ∨ s.c i ≤ 2) :
    5*s.c i*s.H (i+1) < 22*(s.k i*s.q (i+1)) := by
  have g := s.long i f
  have e := s.move i
  have t := s.hr (i+1)
  have c := s.smallC i
  rcases c with c|c|c <;> rw [c] at g e ⊢ <;> linarith only [g,e,t]

theorem unit (f : s.b i ≤ 2 ∨ s.c i ≤ 2) : 1 ≤ s.k i := by
  have c : 0 < s.c i := by have := s.smallC i;unfold Small at this;omega
  have p : 0 < 5*s.c i*s.H (i+1) := by have := s.height (i+1);positivity
  have h := s.residual i f
  by_contra! d
  have t := mul_nonpos_of_nonpos_of_nonneg
    (show s.k i ≤ 0 by omega) (s.qpos (i+1)).le
  omega

theorem decline (f : s.c i=1) : s.W (i+1) ≤ s.W i := by
  have e := s.move i
  rw [f] at e
  have h := mul_le_mul_of_nonneg_right (s.unit i (Or.inr (by omega))) (s.qpos (i+1)).le
  unfold W
  linarith only [e,h]

theorem large_now (f : s.c i ≠ 1) : 27*s.H i < 11*s.W i := by
  have h := s.hr i
  have d := s.short i
  unfold W
  rcases s.smallC i with a|a|a
  · contradiction
  · rw [a] at d
    linarith only [h,d]
  · rw [a] at d
    linarith only [h,d,s.height i]

theorem large : 27*s.H i < 11*s.W i := by
  by_contra! z
  obtain ⟨j,u,l⟩ := s.grows i (s.W i)
  have f : s.W j ≤ s.W i := by
    clear l
    induction j,u using Nat.le_induction with
    | base => exact le_rfl
    | succ m e ih =>
      have y := s.mono e
      have c : s.c m=1 := by
        by_contra h
        have := s.large_now m h
        omega
      exact (s.decline m c).trans ih
  have g : s.q j ≤ s.W j := by unfold W;have := s.rpos j;omega
  exact l.not_ge (g.trans f)

theorem single : s.b i=1 ∨ s.b i=2 := by
  have f := s.large (i+1)
  have a := s.hr (i+1)
  have b : s.r i ≤ s.H (i+1) := (s.hr i).trans (s.mono (Nat.le_succ i))
  have r := s.shrink i
  unfold W at f
  rcases s.smallB i with h|h|h
  · exact Or.inl h
  · exact Or.inr h
  · rw [h] at r
    have := s.qpos (i+1)
    omega

end Stream

end Parity251
#print axioms Parity251.Stream.height
#print axioms Parity251.Stream.residual
#print axioms Parity251.Stream.unit
#print axioms Parity251.Stream.decline
#print axioms Parity251.Stream.large_now
#print axioms Parity251.Stream.large
#print axioms Parity251.Stream.single
