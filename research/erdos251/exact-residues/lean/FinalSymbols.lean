import GapThreshold

/-!
If the retained output count is m, its last l input symbols belong to
the final n-m+l sites. The residue modulo 2^l is already determined by
this small subset. All input indices start at zero.
-/
noncomputable section
namespace Peak251
open Finset Erase251 Remote251

def readSet (U : Finset ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => if i ∈ U then 2*readSet U i + p i else readSet U i

theorem read_eq {U V : Finset ℕ} {n : ℕ} (same : ∀ k < n, k ∈ U ↔ k ∈ V) :
    readSet U n = readSet V n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [readSet,readSet,ih (fun k hk => same k (by omega))]
    simp only [same n (by omega)]

theorem final_symbols (A : Finset ℕ) {n l : ℕ} (ok : l ≤ kept A n) :
    ∃ U ⊆ Ico (kept A n-l) n, U.card = l ∧
      closed A n ≡ readSet U n [MOD 2^l] := by
  induction n generalizing l with
  | zero =>
    simp only [kept,Nat.le_zero] at ok
    exact ⟨∅,empty_subset _,ok.symm,by rw [ok,pow_zero]; exact Nat.modEq_one⟩
  | succ n ih =>
    by_cases h : n ∈ A
    · rw [kept,if_pos h] at ok ⊢
      obtain ⟨U,sub,c,e⟩ := ih ok
      have no : n ∉ U := fun hn => (mem_Ico.mp (sub hn)).2.false
      refine ⟨U,?_,c,?_⟩
      · intro j hj
        obtain ⟨a,b⟩ := mem_Ico.mp (sub hj)
        exact mem_Ico.mpr ⟨a,by omega⟩
      · rwa [closed,if_pos h,readSet,if_neg no]
    · rw [kept,if_neg h] at ok ⊢
      cases l with
      | zero => exact ⟨∅,empty_subset _,rfl,by rw [pow_zero]; exact Nat.modEq_one⟩
      | succ l =>
        obtain ⟨U,sub,c,e⟩ := ih (Nat.le_of_succ_le_succ ok)
        have no : n ∉ U := fun hn => (mem_Ico.mp (sub hn)).2.false
        have same : readSet (insert n U) n = readSet U n := by
          apply read_eq
          intro j hj
          simp [hj.ne]
        refine ⟨insert n U,?_,by rw [card_insert_of_notMem no,c],?_⟩
        · intro j hj
          have sz := size_eq A n
          rcases mem_insert.mp hj with rfl|u
          · exact mem_Ico.mpr ⟨by omega,by omega⟩
          obtain ⟨a,b⟩ := mem_Ico.mp (sub u)
          exact mem_Ico.mpr ⟨by omega,by omega⟩
        · rw [closed,if_neg h,readSet,if_pos (mem_insert_self ..),same,pow_succ']
          exact (e.mul_left' 2).add_right _

end Peak251
#print axioms Peak251.read_eq
#print axioms Peak251.final_symbols
