import FirstWeight

/-!
A long interval of one halving factor has bounded denominators.
The unbounded stream must switch from factor one to factor two.
-/
noncomputable section
namespace Parity251
open Finset
open Classical

namespace Stream
variable (s : Stream) (i : ℕ)

theorem positive : 1 ≤ s.k i := s.unit i (Or.inl (by have := s.single i;omega))

theorem stable (p : s.b (i+1) = s.b i) :
    s.q (i+2) ≤ max (s.q i) (s.q (i+1)) := by
  by_contra! h
  have u := s.move i
  rw [s.shrink (i+1),p,s.shrink i] at u
  have g := mul_le_mul_of_nonneg_right (s.positive i) (s.qpos (i+1)).le
  have c : 0 < s.c i := by have := s.smallC i;unfold Small at this;omega
  have b : 0 < s.b i := by have := s.single i;omega
  have a : 1 ≤ 2*s.c i*s.b i := by
    have v : 0 < 2*s.c i*s.b i := by positivity
    omega
  have t : 0 ≤ s.q (i+2)-s.q (i+1) := by omega
  have v := mul_le_mul_of_nonneg_right a t
  linarith only [v,g,u,show s.q i < s.q (i+2) by omega]

theorem unstable : ¬∀ j, i ≤ j → s.b (j+1) = s.b j := by
  intro h
  obtain ⟨j,v,w⟩ := s.grows i (max (s.q i) (s.q (i+1)))
  have r : max (s.q j) (s.q (j+1)) ≤ max (s.q i) (s.q (i+1)) := by
    clear w
    induction j,v using Nat.le_induction with
    | base => exact le_rfl
    | succ n u ih =>
      exact max_le ((le_max_right _ _).trans ih) ((s.stable n (h n u)).trans ih)
  exact w.not_ge ((le_max_left _ _).trans r)

theorem switch (s : Stream) : ∃ j, s.b j=1 ∧ s.b (j+1)=2 := by
  by_contra! bad
  have k : ∃ i, s.b i=1 := by
    by_contra! f
    apply s.unstable 0
    intro j _
    have a := s.single j
    have b := s.single (j+1)
    have := f j
    have := f (j+1)
    omega
  obtain ⟨j,h⟩ := k
  apply s.unstable j
  intro n v
  have e : s.b n=1 := by
    induction n,v using Nat.le_induction with
    | base => exact h
    | succ m _ ih => exact (s.single (m+1)).resolve_right (bad m ih)
  exact ((s.single (n+1)).resolve_right (bad n e)).trans e.symm

end Stream

end Parity251
#print axioms Parity251.Stream.positive
#print axioms Parity251.Stream.stable
#print axioms Parity251.Stream.unstable
#print axioms Parity251.Stream.switch
