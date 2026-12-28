import WindowBoundary

/-!
The optimal denominator thresholds for the two explicit prime
intervals coincide. The threshold is strictly above two to the
40,993rd power for each normalization.
-/
noncomputable section
namespace Return251
open Finset Principal251
open Classical

open Remote251

def roof₁ := advance Panels.finish.1 Panels.finish.2 4
def roof₂ := advance Doubled.finish.1 Doubled.finish.2 10
def leastDen := Panels.finish.2.2 + roof₁.2

set_option exponentiation.threshold 4194304
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem standard_boundary : Boundary literal (2^38) (2^82025) Panels.finish.2 roof₁ := by
  unfold Boundary
  decide +kernel

theorem doubled_boundary :
    Boundary (2*literal) (2*2^38) (2^82025) Doubled.finish.2 roof₂ := by
  unfold Boundary
  decide +kernel

theorem boundary_same : Doubled.finish.2.2+roof₂.2=leastDen ∧
    Doubled.finish.2.1+roof₂.1=2*(Panels.finish.2.1+roof₁.1) := by decide +kernel

theorem boundary_size : 2^40993 < leastDen ∧ leastDen < 2^40994 := by decide +kernel

theorem standard_denominator (a : ℚ) (h : classicalTotal=a) :
    leastDen ≤ a.den := standard_boundary.forces precise_box a h

theorem pinned_denominator (a : ℚ) (h : total=a) : leastDen ≤ a.den := by
  rw [← boundary_same.1]
  exact doubled_boundary.forces (twice_box precise_box) a h

theorem extended_two_values {M : ℕ} (h : M ≤ 2^40993+targetReturn) :
    TwoValues total delta M :=
  below_denominator pinned_critical
    (fun a e => boundary_size.1.trans_le (pinned_denominator a e)) h

end Return251
#print axioms Return251.standard_boundary
#print axioms Return251.doubled_boundary
#print axioms Return251.boundary_same
#print axioms Return251.boundary_size
#print axioms Return251.standard_denominator
#print axioms Return251.pinned_denominator
#print axioms Return251.extended_two_values
