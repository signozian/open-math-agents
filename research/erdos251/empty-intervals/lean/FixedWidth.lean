import CriticalBlocks

/-!
The only obstruction on a clean block is the least denominator
of the ordinary finite series. Every width smaller than this
denominator fits, subject to the length of the block.
-/
noncomputable section
namespace Interval251
open Finset Remote251 Erase251 Zero251 Limit251 Average251
open Classical

def Gap (t w : ℕ) : Prop :=
  ∃ x ≥ start t, x+w ≤ stopAt t ∧ emptyRun (251*t) x w

variable {t w d a : ℕ}

theorem miss_multiples (h : w < d) (a : ℕ) :
    ∃ x ≥ a, x+w ≤ a+2*w ∧ ∀ m ∈ Ico x (x+w), ¬d ∣ m := by
  by_cases b : ∃ i ∈ Ico a (a+w), d ∣ i
  · obtain ⟨i,v,e⟩ := b
    obtain ⟨l,r⟩ := mem_Ico.mp v
    refine ⟨i+1,by omega,by omega,?_⟩
    intro m hm f
    obtain ⟨p,q⟩ := mem_Ico.mp hm
    have z := Nat.le_of_dvd (show 0 < m-i by omega) (Nat.dvd_sub f e)
    omega
  exact ⟨a,le_rfl,by omega,fun m u z => b ⟨m,u,z⟩⟩

theorem gap_lower (h : 64 ≤ t) (g : ¬exceptional t)
    (c : 2*w ≤ 2^(55*t)) (s : w < first (251*t) ∅) : Gap t w := by
  obtain ⟨a,u,z⟩ := clean_block h g
  obtain ⟨x,l,b,v⟩ := miss_multiples s a
  have r := u.1
  have k := u.2
  refine ⟨x,by omega,by omega,?_⟩
  intro m e A f q
  obtain ⟨i,j⟩ := mem_Ico.mp e
  have y : m ∈ Ico a (a+2^(55*t)) := mem_Ico.mpr ⟨by omega,by omega⟩
  have p := u.member h y
  have mp : 0 < m := lt_of_lt_of_le (by positivity) (p.large h)
  rw [z m y A f q] at q
  exact v m e (hit_multiple mp (p.small h).le q)

theorem gap_upper (h : 64 ≤ t) (p : 0 < d) (c : clears d classicalTotal)
    (g : Gap t w) : w < d := by
  obtain ⟨x,l,u,e⟩ := g
  by_contra! v
  obtain ⟨m,a,b⟩ := period_in_interval p x
  obtain ⟨i,j⟩ := mem_Ico.mp a
  exact e m (mem_Ico.mpr ⟨i,by omega⟩) ∅ (empty_subset _)
    (exact_forced h (in_band h (by omega) (by omega)) (c.scale b))

set_option exponentiation.threshold 12000 in
theorem closed_gap (h : 64 ≤ t) (b : 42000000000000000 ≤ 251*t)
    (g : ¬exceptional t) : Gap t (2^1120) := by
  refine gap_lower h g ?_ ?_
  · rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨i,s⟩ := anchor_exists
  by_contra! a
  have z := anchor_denominator s b (by decide : 1120 ≤ 2048) a
    (by simp [paid]) (fun _ _ _ => notMem_empty _)
  exact z.not_ge ((core_le _ _).trans a)

set_option exponentiation.threshold 12000 in
theorem measured_gap (e : Measured) (h : 64 ≤ t) (b : 2^32 ≤ 251*t)
    (g : ¬exceptional t) : Gap t (2^7296) := by
  refine gap_lower h g ?_ ?_
  · rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  by_contra! a
  have z := large_core e b (by decide : 7296 ≤ 14592) a (empty_subset _)
    (by simp [cost])
  exact z.not_ge ((core_le _ _).trans a)

end Interval251
#print axioms Interval251.miss_multiples
#print axioms Interval251.gap_lower
#print axioms Interval251.gap_upper
#print axioms Interval251.closed_gap
#print axioms Interval251.measured_gap
