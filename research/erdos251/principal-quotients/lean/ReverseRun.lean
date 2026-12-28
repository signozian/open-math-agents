import PulseGap
import RunControl

/-!
The denominator-weighted lengths telescope. A whole run can be
read backwards while accumulating the lower bound on the pulse gap.
-/
noncomputable section
namespace Principal251
open Finset
open Classical

def budget (x : ℝ) (U : Basis) (h l : ℕ) :=
  2*(U.2.2*(h+l)+U.1.2*(turn (angle x U) 0 h+turn (angle x U) 0 l))+U.1.2+U.2.2

def swing (x : ℝ) (U : Basis) (h l : ℕ) :=
  pulse (angle x U) 0 h - pulse (angle x U) 0 l

variable {C D z w i j h l : ℕ} {x : ℝ} {U V : Basis} {u v : Col}

theorem lift_pair (p : 1 ≤ j) (q : Straddle x v (advance u v j))
    (f : PairFits (angle x (v,advance u v j)) h l) :
    ∃ H L : ℕ, PairFits (angle x (u,v)) H L ∧
      budget x (u,v) H L ≤ budget x (v,advance u v j) h l ∧
      swing x (v,advance u v j) h l + j - 2 ≤ swing x (u,v) H L := by
  obtain ⟨H,L,s,r,t,d,e⟩ :=
    increase_gap (pull_back p q).unit q.unit (reciprocal_angle p q) f
  refine ⟨H,L,s,?_,e⟩
  rw [budget,budget,r,t,d]
  have a : 2*(j/2) ≤ j := by omega
  have c := Nat.mul_le_mul_left v.2 a
  simp only [advance]
  nlinarith only [c]

theorem Run.reverse (s : Run C D U V z w i)
    (p : Regular U) (q : Straddle x V.1 V.2) (f : PairFits (angle x V) h l) :
    ∃ H L : ℕ, PairFits (angle x U) H L ∧ budget x U H L ≤ budget x V h l ∧
      swing x V h l + w - z - 3*i ≤ swing x U H L := by
  induction s generalizing h l with
  | nil U z => exact ⟨h,l,f,le_rfl,by push_cast;linarith⟩
  | digit d _ _ =>
    obtain ⟨H,L,r,k,c⟩ := lift_pair d q f
    exact ⟨H,L,r,k,by push_cast;linarith only [c]⟩
  | join first second A B =>
    have t := first.regular p
    obtain ⟨h',l',f',r,y⟩ := B t q f
    obtain ⟨H,L,d,k,e⟩ := A p (second.back t q) f'
    exact ⟨H,L,d,k.trans r,by push_cast;linarith only [y,e]⟩

end Principal251
#print axioms Principal251.lift_pair
#print axioms Principal251.Run.reverse
