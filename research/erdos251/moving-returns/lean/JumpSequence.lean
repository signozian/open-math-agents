import ChangeData

/-!
The remaining obstruction has a purely integral formulation.
All indices in this module count changes, beginning with index zero.
-/
noncomputable section
namespace Parity251
open Finset
open Classical

structure Stream where
  H : ℕ → ℤ
  q : ℕ → ℤ
  r : ℕ → ℤ
  b : ℕ → ℤ
  c : ℕ → ℤ
  k : ℕ → ℤ
  qpos : ∀ i, 0<q i
  rpos : ∀ i, 0<r i
  hq : ∀ i, q i ≤ H i
  hr : ∀ i, r i ≤ H i
  mono : Monotone H
  grows : ∀ (n : ℕ) (m : ℤ), ∃ i, n ≤ i ∧ m < q i
  smallB : ∀ i, Small (b i)
  smallC : ∀ i, Small (c i)
  odd : ∀ i, Odd (k i)
  shrink : ∀ i, r i=b i*q (i+1)
  move : ∀ i, 2*c i*(r (i+1)-r i)=q i-k i*q (i+1)
  short : ∀ i, 49*c i*H i < 44*c i*r i+22*q i
  long : ∀ i, b i ≤ 2 ∨ c i ≤ 2 →
    49*c i*H (i+1) < 44*c i*r i+22*q i

def Trace.stream (T : Trace) : Stream where
  H j := T.H (T.indices j+1)
  q j := T.Q (T.indices j)
  r j := T.Q (T.indices j+1)
  b j := (T.atChange j).b
  c j := (T.atChange j).c
  k j := (T.atChange j).k
  qpos j := T.qpos _
  rpos j := T.qpos _
  hq j := (T.cap _).trans (T.mono (Nat.le_succ _))
  hr j := T.cap _
  mono := fun _ _ h => T.mono (Nat.succ_le_succ (T.increasing.monotone h))
  grows n m := by
    obtain ⟨j,f⟩ := T.large (22*m)
    refine ⟨max n j,le_max_left _ _,?_⟩
    have g := T.increasing.id_le (max n j)
    have y := f.trans (T.mono ((le_max_right n j).trans g))
    have w := Trace.old_large (T.at_index (max n j))
    have u := T.hpos (T.indices (max n j))
    omega
  smallB j := (T.atChange j).stepB
  smallC j := (T.atChange j).stepC
  odd j := (T.atChange j).odd
  shrink j := (T.atChange j).shrink
  move j := (T.atChange j).move
  short j := (T.atChange j).sharp (by omega)
  long j f := by
    apply (T.atChange j).sharp
    have g := (T.atChange j).advance
    have b := (T.atChange j).stepB
    have c := (T.atChange j).stepC
    unfold Small at b c
    omega

end Parity251
#print axioms Parity251.Trace.stream
