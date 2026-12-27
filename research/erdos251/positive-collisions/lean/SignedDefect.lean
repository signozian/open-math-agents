import ShortReturnTest

/-!
The defect of any finite mask is a dyadic rational. It is unchanged
on appending further unedited terms to both numerator calculations.
-/
noncomputable section
namespace Collision251
open Finset Erase251 Remote251 Zero251 Filter

def deficit (A : Finset ℕ) (n : ℕ) : ℤ :=
  (pre n:ℤ)-closed A n

def defect (A : Finset ℕ) (n : ℕ) : ℝ :=
  (deficit A n:ℝ)/2^(kept A n)

def Match (A B : Finset ℕ) (m n : ℕ) : Prop :=
  ∃ z : ℤ, defect A m-defect B n=(z:ℝ)

variable {A B : Finset ℕ} {m n : ℕ}

theorem defect_identity (s : A ⊆ range n) :
    defect A n = (2:ℝ)^A.card*classicalTotal-front A n := by
  have g := Limit251.normalized_word A n
  have t := card_le_card s
  rw [card_range] at t
  have w : A.card+kept A n=n := by rw [kept_eq _ _ s]; omega
  rw [defect,div_eq_iff (by positivity),mul_comm _ ((2:ℝ)^kept A n),
    mul_sub,← mul_assoc,← pow_add,add_comm (kept A n),w,g,T,← classicalTotal_eq,deficit]
  push_cast
  ring

theorem append_defect (s : A ⊆ range n) (t : ℕ) : defect A (n+t)=defect A n := by
  rw [defect_identity (s.trans (range_mono (by omega : n ≤ n+t))),defect_identity s]
  rw [unchanged (show n ≤ n+t by omega) (fun i h _ z =>
      (mem_range.mp (s z)).not_ge h)]

theorem match_diff (s : A ⊆ range m) (t : B ⊆ range n) :
    Match A B m n ↔ ∃ z : ℤ, diff classicalTotal A.card B.card z=front A m-front B n := by
  unfold Match
  rw [defect_identity s,defect_identity t]
  apply exists_congr
  intro z
  unfold diff
  constructor <;> intro h <;> linarith only [h]

theorem match_denominator {q : ℚ} (eq : classicalTotal=(q:ℝ))
    (s : A ⊆ range m) (t : B ⊆ range n) (p : Match A B m n)
    (pos : front B n < front A m) :
    1 ≤ (q.den:ℝ)*(front A m-front B n) := by
  obtain ⟨z,h⟩ := (match_diff s t).mp p
  rw [← h]
  exact grid_lower eq (by rw [h]; exact sub_pos.mpr pos)

end Collision251
#print axioms Collision251.defect_identity
#print axioms Collision251.append_defect
#print axioms Collision251.match_diff
#print axioms Collision251.match_denominator
