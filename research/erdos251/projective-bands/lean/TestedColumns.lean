import SweepCriterion

/-!
Exact integer hypotheses for the all-rank verification. Each
row gives two independent signed multiplier columns. Narrow
coordinates imply the conclusions for all periods and centers.
-/
noncomputable section
namespace Projective251
open Finset Remote251 Erase251 Zero251 Limit251 Average251 Interval251
open Classical

def remainderOf (n : ℕ) (c : Column) : ℤ := c.q*bits n-2^(2*n)*c.z

def small (n : ℕ) (c : Column) : Prop :=
  4*c.q.natAbs ≤ halfSpan n ∧ 4*sizeAt n*(remainderOf n c).natAbs ≤ 2^n

def tested (n : ℕ) : Prop := ∃ c d : Column, independent c d ∧ small n c ∧ small n d

def Survey23 : Prop := ∀ n : ℕ, 64 ≤ n → n ≤ 2^24 → tested n

variable {c : Column} {n : ℕ}

theorem remainder_eval (n : ℕ) (c : Column) :
    ((remainderOf n c).natAbs:ℝ) = 2^(2*n)*|c.gap (refSum n)| := by
  rw [Nat.cast_natAbs,Int.cast_abs,remainderOf]
  push_cast
  rw [← unroll,Column.gap,show (c.q:ℝ)*(2^(2*n)*refSum n)-2^(2*n)*c.z =
    2^(2*n)*(c.q*refSum n-c.z) by ring,abs_mul,
    abs_of_pos (show (0:ℝ)<2^(2*n) by positivity)]

theorem small.narrow (p : small n c) : narrow n c := by
  constructor
  · rw [← Int.cast_abs,← Nat.cast_natAbs]
    exact_mod_cast p.1
  have a : (4:ℝ)*height n*((remainderOf n c).natAbs:ℝ) ≤ 2^n := by
    unfold height
    exact_mod_cast p.2
  rw [remainder_eval,show (2:ℝ)^(2*n)=2^n*2^n by rw [← pow_add,two_mul]] at a
  have z := congrArg (fun x : ℝ => (2:ℝ)^n*x) (radial n)
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<2^n*2^n by positivity)
  linarith only [z,a]

theorem tested.net (g : tested n) : Net n := by
  obtain ⟨a,b,v,x,y⟩ := g
  exact ⟨a,b,v,small.narrow x,small.narrow y⟩

theorem tested.sweep (g : tested n) : Sweep n := by
  intro L v k
  obtain ⟨m,r,y⟩ := (tested.net g).translate L v k
  have a : halfSpan n ≤ lengthAt n := by
    rw [show lengthAt n=halfSpan n*sizeAt n by unfold lengthAt halfSpan;ring]
    exact Nat.le_mul_of_pos_right _ (size_pos _)
  exact ⟨m,mem_Ico.mpr (by obtain ⟨l,h⟩ := mem_Ico.mp r;omega),y⟩

theorem survey_interval (s : Survey23) (l : 64 ≤ n) (u : n ≤ 2^24) :
    observed n ∧ Sweep n :=
  ⟨Net.observed (tested.net (s n l u)),tested.sweep (s n l u)⟩

theorem sufficient (w : ∀ N : ℕ, ∃ n ≥ N, tested n) : type_of% @Erdos251.erdos_251 := by
  apply pinned_band_iff.mpr
  intro N
  obtain ⟨n,l,g⟩ := w N
  exact ⟨n,l,Net.observed (tested.net g)⟩

end Projective251
#print axioms Projective251.remainder_eval
#print axioms Projective251.small.narrow
#print axioms Projective251.tested.net
#print axioms Projective251.tested.sweep
#print axioms Projective251.survey_interval
#print axioms Projective251.sufficient
