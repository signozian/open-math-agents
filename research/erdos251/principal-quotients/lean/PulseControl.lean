import ErrorRatio
import DigitRun

/-!
A moving allowance of four minus the current step absorbs every
rounding in the length recursion. Once the next denominator exceeds
the original length, at most four terms remain.
-/
noncomputable section
namespace Principal251
open Finset
open Classical

def Fits (x : ℝ) (M : ℕ) (U : Basis) (n : ℕ) : Prop :=
  (n:ℝ) ≤ M*|err x U.1| + 4 - angle x U

def Controlled (x : ℝ) (M D : ℕ) (U : Basis) (z : ℕ) : Prop :=
  ∀ (t : ℝ) (n : ℕ), Fits x M U n →
    |pulse (angle x U) t n| + z + 1 ≤ allowance (4*D) M

variable {a b x : ℝ} {j n M : ℕ} {u v : Col} {U : Basis}

theorem angle_slack (s : UnitStep a) (t : UnitStep b) (p : 1 ≤ j) (e : 1/a=j+b) :
    (4-a)*a+1 ≤ 4-b := by
  have r : 1 = a*(j+b) := by
    rw [← e,mul_one_div,div_self s.1.ne']
  have d : a*b ≤ 1-a := by
    have h : 1 ≤ (j:ℝ) := by exact_mod_cast p
    nlinarith only [r,mul_le_mul_of_nonneg_left h s.1.le]
  have v : b ≤ 2*(1-a) := by
    rcases le_total a (1/2) with l|l
    · linarith only [t.2,l]
    nlinarith only [d,mul_le_mul_of_nonneg_right l t.1.le]
  nlinarith only [v,sq_nonneg (1-a)]

theorem Fits.next (h : Fits x M (u,v) n) (p : 1 ≤ j)
    (g : Straddle x v (advance u v j)) (t : ℝ) :
    Fits x M (v,advance u v j) (turn (angle x (u,v)) t n) := by
  have d := pull_back p g
  have w := angle_slack d.unit g.unit p (reciprocal_angle p g)
  have f := mul_le_mul_of_nonneg_right h d.unit.1.le
  have q := turn_bound d.unit t n
  have r := congrArg (fun y : ℝ => (M:ℝ)*y) d.scale
  unfold Fits
  dsimp only at f r ⊢
  linarith only [f,q,w,r]

theorem Fits.terminal (h : Fits x M U n) (u : Regular U)
    (g : Straddle x U.1 U.2) (k : M < U.2.2) (t : ℝ) :
    |pulse (angle x U) t n| ≤ 16 := by
  have b := u.1.scale_bound g
  have r := mul_lt_mul_of_pos_right (by exact_mod_cast k : (M:ℝ) < U.2.2) g.left
  have s : 0 < angle x U := g.unit.1
  have f : (n:ℝ) < 5 := by unfold Fits at h;linarith only [h,s,b,r]
  have w : n ≤ 4 := Nat.le_of_lt_succ (by exact_mod_cast f)
  exact (pulse_trivial _ _ _).trans (by exact_mod_cast (show 4*n ≤ 16 by omega))

end Principal251
#print axioms Principal251.angle_slack
#print axioms Principal251.Fits.next
#print axioms Principal251.Fits.terminal
