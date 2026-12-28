import BlockSeparation

/-!
Three endpoints per dyadic scale cover every integer input factor
through 20971520. A row ending at u controls all t in [3u/4,u].
-/
noncomputable section
namespace Interval251
open Finset Remote251 Erase251 Zero251 Limit251 Average251
open Classical

def SurveyRow (u : ℕ) : Prop := verifiedBlock (251*u) (114*u+256) (57*u)

def Survey : Prop :=
  ∀ j : ℕ, 4 ≤ j → j ≤ 22 → ∀ a : ℕ, 3 ≤ a → a ≤ 5 → SurveyRow (a*2^j)

variable {j t u : ℕ}

theorem cover_rows (l : 64 ≤ t) (p : 4 ≤ j) (h : t ≤ 5*2^j) :
    ∃ i : ℕ, 4 ≤ i ∧ i ≤ j ∧ ∃ a : ℕ, 3 ≤ a ∧ a ≤ 5 ∧
      t ≤ a*2^i ∧ 3*(a*2^i) ≤ 4*t := by
  induction j,p using Nat.le_induction with
  | base =>
    norm_num at h
    exact ⟨4,le_rfl,le_rfl,5,by decide,le_rfl,h,by norm_num;omega⟩
  | succ j p ih =>
    by_cases k : t ≤ 5*2^j
    · obtain ⟨i,a,b,z,v⟩ := ih k
      exact ⟨i,a,by omega,z,v⟩
    by_cases z : t ≤ 3*2^(j+1)
    · exact ⟨j+1,by omega,le_rfl,3,le_rfl,by decide,z,by rw [pow_succ];omega⟩
    by_cases w : t ≤ 4*2^(j+1)
    · exact ⟨j+1,by omega,le_rfl,4,by decide,by decide,w,by omega⟩
    exact ⟨j+1,by omega,le_rfl,5,by decide,le_rfl,h,by omega⟩

theorem Survey.row (g : Survey) (l : 64 ≤ t) (h : t ≤ 20971520) :
    ∃ u : ℕ, t ≤ u ∧ 3*u ≤ 4*t ∧ u ≤ 20971520 ∧ SurveyRow u := by
  obtain ⟨j,a,b,c,d,e,p,q⟩ := cover_rows l (by decide : 4 ≤ 22) h
  have v : c*2^j ≤ 5*2^22 := Nat.mul_le_mul e (Nat.pow_le_pow_right (by decide) b)
  exact ⟨c*2^j,p,q,v,g j a b c d e⟩

theorem row_size (h : u ≤ 20971520) : 251*u+(114*u+256) ≤ 2^34 := by omega

theorem SurveyRow.excludes (g : SurveyRow u) (h : u ≤ 20971520)
    (l : 64 ≤ t) (v : t ≤ u) (w : 3*u ≤ 4*t)
    {b : ℕ} {y : ℝ} (p : 0 < b) (q : b ≤ 2^(57*t)) (c : clears (2^(251*t)*b) y) :
    1 < (2:ℝ)^(501*t)*|classicalTotal-y| := by
  have a := block_avoids g (row_size h) p
    (q.trans (Nat.pow_le_pow_right (by decide) (by omega))) (by omega) c
  exact a.trans_le (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (by omega)) (abs_nonneg _))

end Interval251
#print axioms Interval251.cover_rows
#print axioms Interval251.Survey.row
#print axioms Interval251.row_size
#print axioms Interval251.SurveyRow.excludes
