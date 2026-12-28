import ExactZero
import SharedReturn

/-!
Integer-only interfaces for larger computations. These remain
hypotheses of all the large-range conclusions. The closed checks
through the 40,990th exponent do not depend on them.
-/
noncomputable section
namespace Principal251
open Finset
open Classical

open Remote251

def Checked (a C D W H Q B : ℕ) : Prop :=
  ∃ (V : Basis) (cost count : ℕ), Run C D (startBasis a) V 0 cost count ∧
    B < V.2.2 ∧ Q*V.2.1 < W*V.2.2 ∧
    (V.1.2+V.2.2)*(W+H) < Q*(V.1.1+V.2.1)

variable {a C D W H Q B : ℕ} {x : ℝ}

theorem Checked.bounds (s : Checked a C D W H Q B) (f : Box x W H Q)
    {b : ℕ} (l : 0 < b) (k : b ≤ B) : Separated C x b ∧ Accurate D x b := by
  obtain ⟨V,w,i,u,t,y,z⟩ := s
  have g : Straddle x V.1 V.2 := f.straddle y z
  exact ⟨range_from_endpoint rfl (start_regular a) u.covers g l (k.trans_lt t),
    u.accurate g l (k.trans_lt t)⟩

def depth : ℕ := 2^31
def length : ℕ := 2*depth+256

def StandardCheck := Checked 3 35 11 (pre length) (2^88) (2^length) (2^depth)
def PinnedCheck := Checked 7 18 7 (2*(pre length)) (2*2^88) (2^length) (2^depth)
def PeakCheck (p q : ℕ) := ReturnCheck (pre length) (2^88) (2^length) (2^depth) p q

theorem long_box : Box classicalTotal (pre length) (2^88) (2^length) := by
  exact original_box (L:=length) (H:=2^88) (by unfold length depth;decide +kernel)

theorem standard_bounds (s : StandardCheck) {b : ℕ} (p : 0 < b) (t : b ≤ (2^depth)) :
    Separated 35 classicalTotal b ∧ Accurate 11 classicalTotal b :=
  Checked.bounds s long_box p t

theorem pinned_bounds (s : PinnedCheck) {b : ℕ} (p : 0 < b) (t : b ≤ (2^depth)) :
    Separated 18 total b ∧ Accurate 7 total b :=
  Checked.bounds s (twice_box long_box) p t

theorem peak_counts {p q : ℕ} (s : PeakCheck p q) :
    Profile classicalTotal (1/(2^depth:ℕ)) q 37 ∧ Profile total (1/(2^depth:ℕ)) q 18 ∧
    countZero classicalTotal (1/(2^depth:ℕ)) (2^depth) = 14 ∧ countZero total (1/(2^depth:ℕ)) (2^depth) = 14 := by
  obtain ⟨a,b⟩ := ReturnCheck.profiles s long_box
  rw [show 2*classicalTotal=total by rw [classicalTotal_eq];ring] at b
  have z := (ReturnCheck.which s).2
  exact ⟨a,b,(a.2.1 (2^depth) (by rw [z];decide)).trans z,
    (b.2.1 (2^depth) (by rw [z];decide)).trans z⟩

end Principal251
#print axioms Principal251.Checked.bounds
#print axioms Principal251.long_box
#print axioms Principal251.standard_bounds
#print axioms Principal251.pinned_bounds
#print axioms Principal251.peak_counts
