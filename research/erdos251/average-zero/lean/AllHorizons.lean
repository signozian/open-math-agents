import SimultaneousExit

/-!
The numerical certificate is unnecessary for the asymptotic
direction. At a common cut with no small denominator, the full
reciprocal cost is bounded by a geometric tail.
-/
noncomputable section
namespace Average251
open Finset Remote251 Erase251 Zero251 Limit251
open Classical

open Filter

variable {k n : ℕ}

theorem tail_only (h : 32 ≤ n) (l : 45056 ≤ k)
    (z : ∀ A ⊆ range n, 2^k < first n A) :
    ∑ A ∈ (range n).powerset, bill n A ≤ 16 * decay (8/9) k := by
  let I := (range n).powerset.image (rankBits n)
  have v (j : ℕ) (hj : j ∈ I) : k ≤ j := by
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hj
    by_contra! u
    have e := Nat.le_pow_clog (by decide : 1<2) (first n A)
    exact (z A (mem_powerset.mp ha)).not_ge (e.trans (Nat.pow_le_pow_right (by decide) u.le))
  have w := sum_decay I (by norm_num : (0:ℝ) ≤ 8/9) le_rfl (by omega : 100 ≤ k) v
  have a := (sum_le_sum (fun i hi => due_large h (l.trans (v i hi)))).trans w
  unfold due binSet at a
  rw [sum_fiberwise_of_maps_to (t:=I)
    (fun _ e => mem_image_of_mem (rankBits n) e)] at a
  exact a

theorem decay_below {ε : ℝ} (p : 0 < ε) :
    ∃ k ≥ 45056, 16 * decay (8/9) k < ε := by
  have m := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 15/16) (by norm_num)
  have v := m.const_mul (16*decay (8/9) 45056)
  rw [mul_zero] at v
  obtain ⟨j,hj⟩ := (v.eventually_lt_const p).exists
  refine ⟨45056+j,by omega,?_⟩
  have z := decay_later (by norm_num : (0:ℝ) ≤ 8/9) le_rfl
    (by decide : 100 ≤ 45056) j
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left z (by norm_num))
    (by rwa [← mul_assoc])

def UniformZero : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N, ∀ D : ℕ, 0 < D → average n D < ε

theorem uniform_of_irrational (h : Irrational classicalTotal) : UniformZero := by
  intro ε p N
  obtain ⟨k,l,w⟩ := decay_below p
  obtain ⟨n,y,z⟩ := all_first_grow h (2^k) (max N 32)
  have u : 32 ≤ n := by omega
  refine ⟨n,by omega,fun _ d => ?_⟩
  exact ((average_le d (prefix_pos u le_rfl)).trans (tail_only u l z)).trans_lt w

end Average251
#print axioms Average251.tail_only
#print axioms Average251.decay_below
#print axioms Average251.uniform_of_irrational
