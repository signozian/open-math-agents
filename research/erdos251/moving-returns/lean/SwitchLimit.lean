import SwitchEvent

/-!
The two sides of an upward switch force incompatible bounds.
The integer comparisons give the constant 22/49 exactly.
-/
noncomputable section
namespace Parity251
open Finset
open Classical

namespace Stream
variable (s : Stream) (i : ℕ)

theorem entry (h : s.b i=1) :
    2*s.r (i+1) ≤ s.H i + s.q (i+1) := by
  have a := s.shrink i
  rw [h,one_mul] at a
  have u := s.move i
  have v := mul_le_mul_of_nonneg_right (s.positive i) (s.qpos (i+1)).le
  have f := s.hq i
  have g : s.q (i+1) ≤ s.H i := a ▸ s.hr i
  rcases s.smallC i with c|c|c <;> rw [c] at u <;> linarith only [u,v,f,g,a]

theorem exit_height (h : s.b i=2) :
    10*s.H (i+1) < 11*s.r i := by
  have p := s.shrink i
  rw [h] at p
  have f := s.large (i+1)
  unfold W at f
  have := s.hr (i+1)
  omega

theorem exit_unit (h : s.b i=2) : s.k i=1 := by
  by_contra z
  have a : 3 ≤ s.k i := by
    have := s.odd i
    rw [Int.odd_iff] at this
    have := s.positive i
    omega
  have f := s.large (i+1)
  unfold W at f
  have p := s.shrink i
  rw [h] at p
  have g := mul_le_mul_of_nonneg_right a (s.qpos (i+1)).le
  have u := s.move i
  have m : s.H i ≤ s.H (i+1) := s.mono (Nat.le_succ i)
  have q := (s.hq i).trans m
  have r := (s.hr i).trans m
  rcases s.smallC i with c|c|c <;> rw [c] at u <;>
    linarith only [f,p,g,u,q,r,s.height (i+1)]

theorem exit_cost (h : s.b i=2) : s.c i=1 ∨ s.c i=2 := by
  have f := s.residual i (Or.inl h.le)
  rw [s.exit_unit i h] at f
  have p := s.shrink i
  rw [h] at p
  have g := s.hr i
  have m : s.H i ≤ s.H (i+1) := s.mono (Nat.le_succ i)
  have u := s.height i
  rcases s.smallC i with a|a|a
  · exact Or.inl a
  · exact Or.inr a
  · rw [a] at f
    linarith only [f,p,g,m,u]

theorem impossible (s : Stream) : False := by
  obtain ⟨i,h,j⟩ := s.switch
  have e := s.entry i h
  have f := s.exit_height (i+1) j
  have u := s.move (i+1)
  rw [s.exit_unit (i+1) j] at u
  have v := s.shrink (i+1)
  rw [j] at v
  have t := s.hr (i+1+1)
  have m : s.H i ≤ s.H (i+1+1) := s.mono (by omega)
  rcases s.exit_cost (i+1) j with a|a <;> rw [a] at u <;>
    linarith only [e,f,u,v,t,m,s.height (i+1+1)]

end Stream

theorem Trace.impossible (T : Trace) : False := T.stream.impossible

end Parity251
#print axioms Parity251.Stream.entry
#print axioms Parity251.Stream.exit_height
#print axioms Parity251.Stream.exit_unit
#print axioms Parity251.Stream.exit_cost
#print axioms Parity251.Stream.impossible
#print axioms Parity251.Trace.impossible
