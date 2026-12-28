import RunnerUp26
import HeightPath

/-!
The order of the quantifiers specifies the minimax problem.
The height path can use all the data in the sample before selecting
even its first entry.
-/
noncomputable section
namespace Parity251
open Finset
open Classical

def Admissible (B : ℕ) (H : ℕ → ℕ) := Monotone H ∧ ∀ n, 1 ≤ H n ∧ H n ≤ B

def Row (n h : ℕ) (v : ℝ) :=
  ∀ q : ℕ, 0 < q → q ≤ h → ∀ z : ℤ, v ≤ (h:ℝ) * |(q:ℝ)*phase n-z|

def Forces (B : ℕ) (v : ℝ) :=
  ∀ H : ℕ → ℕ, Admissible B H → ∃ n, n < 65536 ∧ Row n (H n) v

def Attains (B : ℕ) (v : ℝ) :=
  ∃ H : ℕ → ℕ, Admissible B H ∧
    ∀ n, n < 65536 → ∃ q : ℕ, 0 < q ∧ q ≤ H n ∧
      ∃ z : ℤ, (H n:ℝ) * |(q:ℝ)*phase n-z| ≤ v

def Exact (B : ℕ) (v : ℝ) := Forces B v ∧ Attains B v

variable {B : ℕ} {u v : ℝ}

theorem compare_values (f : Forces B u) (g : Attains B v) : u ≤ v := by
  obtain ⟨H,h,l⟩ := g
  obtain ⟨n,t,a⟩ := f H h
  obtain ⟨q,p,w,z,r⟩ := l n t
  exact (a q p w z).trans r

theorem unique_value (f : Exact B u) (g : Exact B v) : u=v :=
  le_antisymm (compare_values f.1 g.2) (compare_values g.1 f.2)

theorem force_at {strict : Bool} {n j L : ℕ}
    (f : Route strict n 2 j L) (p : n < 65536) (z : B < L)
    (k : ∀ a : ℤ, v ≤ |phase n-a|) (e : v < 1/2) : Forces B v := by
  intro H h
  by_cases w : H n = 1
  · refine ⟨n,p,?_⟩
    rw [w]
    intro q g y a
    have : q = 1 := by omega
    simpa [this] using k a
  have t : ∃ i, i < 65536 ∧ High i (H i) := by
    by_contra! l
    have r := f.barrier H h.1 (by have := (h.2 n).1;omega) l
    exact z.not_ge (r.trans (h.2 j).2)
  obtain ⟨i,m,a⟩ := t
  refine ⟨i,m,?_⟩
  intro q g y b
  linarith only [a q g y b,e]

theorem separated_peaks : innerPeak < peak := by
  obtain ⟨a,k⟩ := peak_other (n:=34674) (by decide) (by decide)
  exact (innerPeak_here a).trans_lt (k.trans peak_bounds.1)

end Parity251
#print axioms Parity251.compare_values
#print axioms Parity251.unique_value
#print axioms Parity251.force_at
#print axioms Parity251.separated_peaks
