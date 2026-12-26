import ClosedNumerator
import StabilityBudget

/-!
Match an arbitrary prefix of a genuine prime subsequence to the finite
decoder. The size restriction on the index map is the one already
included in Thin251.Schedule.
-/
noncomputable section
namespace Erase251
open Finset Remote251 Thin251

def mask (s : Schedule) (N : ℕ) : Finset ℕ := by
  classical
  exact (range N).filter (fun i => i ∉ Set.range s.index)

theorem dropped {s : Schedule} {N i : ℕ} (hi : i < N) :
    i ∈ mask s N ↔ i ∉ Set.range s.index := by
  classical
  simp [mask,hi]

theorem inside (s : Schedule) (N : ℕ) : mask s N ⊆ range N := by
  classical
  exact filter_subset _ _

theorem prefix_tail (s : Schedule) (N i : ℕ) (hi : i ≤ N) :
    let k := kept (mask s N) i
    i ≤ s.index k ∧ (∀ j < k, s.index j < i) ∧
      walk (mask s N) (s.tail 0) i = s.tail k := by
  induction i with
  | zero => exact ⟨by simp,by simp [kept],rfl⟩
  | succ i ih =>
    obtain ⟨a,b,c⟩ := ih (by omega)
    dsimp only
    rw [kept,walk]
    by_cases h : i ∈ mask s N
    · rw [if_pos h,if_pos h]
      have e := (dropped hi).mp h
      have ne : i ≠ s.index (kept (mask s N) i) := fun z => e ⟨_,z.symm⟩
      exact ⟨by omega,fun j hj => (b j hj).trans (by omega),c⟩
    · rw [if_neg h,if_neg h]
      obtain ⟨j,hj⟩ := not_not.mp (mt (dropped hi).mpr h)
      have u : kept (mask s N) i ≤ j := le_of_not_gt (fun lt => (b j lt).ne hj)
      have e : s.index (kept (mask s N) i) = i :=
        (s.rising.monotone u).trans_eq hj |>.antisymm a
      have gt := s.rising (Nat.lt_succ_self (kept (mask s N) i))
      rw [e] at gt
      refine ⟨gt,?_,?_⟩
      · intro l hl
        exact Nat.lt_succ_of_le ((s.rising.monotone (Nat.le_of_lt_succ hl)).trans_eq e)
      · rw [s.advance,Schedule.label,e,c]

theorem allowance_cut (s : Schedule) (k N : ℕ) (le : k ≤ N) :
    s.tail k ≤ allowance N := by
  have t := s.later (2*N) N
  rw [show 2*N+N=3*N by omega] at t
  have h := div_le_div_of_nonneg_right (s.enclosed (3*N)).2 (by positivity : (0:ℝ) ≤ 2^N)
  have p := s.tail_mono (by omega : k ≤ 2*N)
  unfold allowance
  linarith only [h,t,p,s.label_log N]

theorem actual_walk (s : Schedule) (N : ℕ) :
    T N ≤ walk (mask s N) (s.tail 0) N ∧
    walk (mask s N) (s.tail 0) N ≤ allowance N := by
  obtain ⟨a,_,e⟩ := prefix_tail s N N le_rfl
  have mono : Monotone T := monotone_nat_of_le_succ fun i =>
    sub_nonneg.mp ((progress i).symm ▸ G_nonneg i)
  rw [e]
  refine ⟨(mono a).trans (s.old_le _),allowance_cut s _ N ?_⟩
  rw [kept_eq _ _ (inside s N)]
  omega

theorem base_allowance (N : ℕ) : T N ≤ allowance N :=
  let full : Schedule := ⟨id,strictMono_id,fun i => by change i ≤ 2*i+2; omega⟩
  (full.old_le N).trans (allowance_cut full N N le_rfl)

end Erase251
#print axioms Erase251.prefix_tail
#print axioms Erase251.actual_walk
#print axioms Erase251.base_allowance
