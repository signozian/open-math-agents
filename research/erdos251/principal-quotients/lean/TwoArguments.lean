import ReverseRun
import InitialPulse

/-!
Starting at the zero pair at the last denominator yields two
arguments small enough to use in a single interval of multipliers.
-/
noncomputable section
namespace Principal251
open Finset
open Classical

variable {C D a w i : ℕ} {x : ℝ} {V : Basis}

theorem Run.two_arguments (r : Run C D (startBasis a) V 0 w i)
    (g : Straddle x V.1 V.2) :
    ∃ h l : ℕ, h+l+1 ≤ V.2.2 ∧ (w:ℝ)-3*i ≤ pulse x 0 h - pulse x 0 l := by
  have p := start_regular a
  have u : UnitStep (angle x V) := g.unit
  have f : PairFits (angle x V) 0 0 := by
    rw [PairFits,residue_zero u]
    exact ⟨by linarith only [u.1],le_rfl,le_rfl,by norm_num⟩
  obtain ⟨h,l,_,b,k⟩ := r.reverse p g f
  refine ⟨h,l,?_,?_⟩
  · have t := (r.regular p).2.2
    simp [budget,startBasis,turn,point] at b
    omega
  have z := r.back p g
  rw [swing,swing,sub_self,start_pulse z,start_pulse z] at k
  push_cast at k
  linarith only [k]

end Principal251
#print axioms Principal251.Run.two_arguments
