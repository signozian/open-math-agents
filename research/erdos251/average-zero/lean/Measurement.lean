import BlockPrice
import ProtectedBlock

/-!
The finite hypotheses for the numerical run. They involve only
ordinary primes, nonnegative integers and two exact comparisons per
position or block. Their verification is external to the Lean kernel.
-/
noncomputable section
namespace Average251
open Finset Remote251 Erase251 Zero251 Limit251
open Classical

def strips : Finset ℕ := Ico 300 262144

def start (j : ℕ) := j*14720

def Measured : Prop :=
  ∃ price : ℕ → ℕ,
    (∀ j ∈ strips, guardWord (originalBlock (start j) 14720) (2^14720) (2^80) (2^7296)) ∧
    (∀ j ∈ strips, ∀ i : ℕ, start j ≤ i → i < start j+14720 → Stamp i (price j)) ∧
    10752*units < ∑ j ∈ strips, price j

theorem ends {j : ℕ} (s : j ∈ strips) :
    1048576 ≤ start j ∧ start j+14720+13 ≤ 2^32 := by
  obtain ⟨a,b⟩ := mem_Ico.mp s
  unfold start
  omega

variable {A : Finset ℕ} {n : ℕ}

theorem light_strip (g : Measured) (hn : 2^32 ≤ n) (s : A ⊆ range n)
    (h : cost (refSum n) A ≤ 10752) :
    ∃ j ∈ strips, fresh A (start j) 14720 := by
  obtain ⟨price,_,stamp,high⟩ := g
  have l : 32 ≤ n := by omega
  by_contra no
  have hit (j : ℕ) (e : j ∈ strips) :
      ∃ i : ℕ, start j ≤ i ∧ i < start j+14720 ∧ i ∈ A := by
    by_contra u
    exact no ⟨j,e,fun i a b x => u ⟨i,a,b,x⟩⟩
  choose! f hf using hit
  have inj : Set.InjOn f ↑strips := by
    intro i hi j hj eq
    have a := hf i hi
    have b := hf j hj
    unfold start at a b
    omega
  have sub : strips.image f ⊆ A := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact (hf j hj).2.2
  let val := fun i => (units:ℝ)*fee (ratio (refSum n) i)
  have w : (↑(∑ j ∈ strips, price j):ℝ) ≤ ∑ i ∈ strips.image f, val i := by
    rw [Nat.cast_sum,sum_image inj]
    apply sum_le_sum
    intro j hj
    obtain ⟨a,b,_⟩ := hf j hj
    have y := (ends hj).2
    exact lower_fee l (by omega) (stamp j hj (f j) a b)
  have z : (∑ i ∈ strips.image f, val i) ≤ ∑ i ∈ A, val i := by
    apply sum_le_sum_of_subset_of_nonneg sub
    intro i hi _
    have r := ratio_bounds (prefix_pos l (show i+1 ≤ n from mem_range.mp (s hi)))
    exact mul_nonneg (Nat.cast_nonneg _) (le_min r.1.le (by norm_num))
  have v := w.trans z
  unfold val at v
  rw [← mul_sum] at v
  have t : (10752:ℝ)*units < ↑(∑ j ∈ strips, price j) := by exact_mod_cast high
  unfold cost at h
  linarith only [v,t,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) units)]

end Average251
#print axioms Average251.ends
#print axioms Average251.light_strip
