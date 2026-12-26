import FiveCuts

/-!
The benchmark contains every nonempty history ending at its kth
retained label by input rank 3k. Compare it with the weight of all
nonempty hits at denominator d times 2^k and shift zero.
-/
noncomputable section
namespace Limit251
open Finset Remote251 Erase251 Zero251
open Classical

def pool (k : ℕ) :=
  (range (3*k)).powerset.filter fun A =>
    A.Nonempty ∧ ∃ i ≤ 3*k, A ⊆ range i ∧ kept A i = k ∧ i-1 ∉ A

def benchmark (k j : ℕ) :=
  ∑ A ∈ pool k, weight (refSum (4*k+j)) A

def sample (d k j : ℕ) :=
  (lattice (4*k+j) (d*2^k) 0).filter (fun A => A.Nonempty)

def actual (d k j : ℕ) :=
  ∑ A ∈ sample d k j, weight (refSum (4*k+j)) A

variable {d k j : ℕ}

theorem pool_nonempty (p : 0 < k) : (pool k).Nonempty := by
  have s : ({0} : Finset ℕ) ⊆ range (k+1) :=
    singleton_subset_iff.mpr (mem_range.mpr (by omega))
  refine ⟨{0},mem_filter.mpr ⟨mem_powerset.mpr (s.trans (range_mono (by omega))),
    singleton_nonempty _,k+1,by omega,s,?_,?_⟩⟩
  · rw [kept_eq _ _ s,card_singleton]; omega
  · simp [p.ne']

theorem Sized.positive (s : Sized d k j) (hd : 0 < d) : 0 < benchmark k j := by
  have l : 0 < base (refSum (4*k+j)) (4*k+j) := by linarith only [s.height hd]
  apply sum_pos _ (pool_nonempty s.1)
  intro A ha
  have sub : A ⊆ range (3*k) := mem_powerset.mp (mem_filter.mp ha).1
  exact weight_pos l (sub.trans (range_mono (by omega)))

theorem forcing (s : Sized d k j) {a : ℤ} (grid : (d:ℝ)*classicalTotal = a) :
    pool k ⊆ sample d k j := by
  intro A h
  obtain ⟨_,ne,i,hi,u,e,_⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨zero_shift grid u e hi (Nat.le_add_right _ _) s.2.2,ne⟩

theorem amplified_lower (hd : 0 < d) (s : Sized d k j)
    {a : ℤ} (grid : (d:ℝ)*classicalTotal = a) :
    benchmark k j ≤ actual d k j := by
  have l : 0 < base (refSum (4*k+j)) (4*k+j) := by linarith only [s.height hd]
  exact sum_le_sum_of_subset_of_nonneg (forcing s grid) fun _ e _ =>
    (weight_pos l (mem_powerset.mp (mem_filter.mp (mem_filter.mp e).1).1)).le

def Saving : Prop :=
  ∀ d : ℕ, 0 < d → ∃ k j : ℕ, Sized d k j ∧ actual d k j < benchmark k j

theorem repeated_zero (h : Irrational total) (hd : 0 < d) (K : ℕ) :
    ∃ k ≥ K, ∃ j : ℕ, Sized d k j ∧ actual d k j = 0 ∧ 0 < benchmark k j := by
  obtain ⟨k,kl,j,s,empty⟩ := empty_five (sufficient (pinned_iff.mp h)) hd K
  exact ⟨k,kl,j,s,by simp [actual,sample,empty],s.positive hd⟩

theorem amplified_iff : Irrational total ↔ Saving := by
  constructor
  · intro h d hd
    obtain ⟨k,_,j,s,e,p⟩ := repeated_zero h hd 0
    exact ⟨k,j,s,e.trans_lt p⟩
  · intro h
    apply pinned_iff.mpr
    apply necessary
    by_contra no
    obtain ⟨q,hq⟩ := exists_rat_of_not_irrational no
    have a : (q.den:ℝ)*classicalTotal = (q.num:ℝ) := by
      rw [hq,Rat.cast_def]
      field_simp [show (q.den:ℝ) ≠ 0 by exact_mod_cast q.den_nz]
    obtain ⟨k,j,s,v⟩ := h q.den q.den_pos
    exact v.not_ge (amplified_lower q.den_pos s a)

theorem exact_target (h : Saving) : type_of% @Erdos251.erdos_251 :=
  amplified_iff.mpr h

end Limit251
#print axioms Limit251.forcing
#print axioms Limit251.amplified_lower
#print axioms Limit251.repeated_zero
#print axioms Limit251.amplified_iff
#print axioms Limit251.exact_target
