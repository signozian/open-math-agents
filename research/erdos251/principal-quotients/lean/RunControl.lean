import PulseControl

/-!
The run is read backwards for error signs and reciprocal sums.
Stopping at the first denominator larger than the requested length
ensures that the accumulated price uses only that length.
-/
noncomputable section
namespace Principal251
open Finset
open Classical

variable {x : ℝ} {M C D z w i j : ℕ} {U V : Basis} {u v : Col}

theorem one_control (p : 1 ≤ j) (s : z+(j+1)+17 ≤ allowance (4*D) v.2)
    (r : Regular (v,advance u v j)) (g : Straddle x v (advance u v j)) (l : v.2 ≤ M)
    (last : M < (advance u v j).2 ∨ Controlled x M D (v,advance u v j) (z+(j+1))) :
    Controlled x M D (u,v) z := by
  intro t n f
  have a := f.next p g t
  have e := reciprocal_angle p g
  have d := pulse_bound (pull_back p g).unit e t n
  rw [e] at d
  rcases last with k|k
  · have b := a.terminal r g k (moved (angle x (u,v)) t)
    have y : (z:ℝ)+(j+1)+17 ≤ allowance (4*D) M :=
      by exact_mod_cast s.trans (price_mono _ l)
    linarith only [d,g.unit.2,b,y]
  have b := k (moved (angle x (u,v)) t) _ a
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_one] at b
  linarith only [d,g.unit.2,b]

theorem Run.control (h : Run C D U V z w i) (p : Regular U)
    (g : Straddle x V.1 V.2) (l : U.2.2 ≤ M)
    (last : M < V.2.2 ∨ Controlled x M D V w) :
    Controlled x M D U z := by
  induction h with
  | nil U z => exact last.resolve_left (not_lt.mpr l)
  | digit a b s =>
    exact one_control a s ((Run.digit a b s).regular p) g l last
  | @join U V W z s w i j first second L R =>
    have r := first.regular p
    apply L p (second.back r g) l
    rcases lt_or_ge M V.2.2 with k|k
    · exact Or.inl k
    exact Or.inr (R r g k last)

end Principal251
#print axioms Principal251.one_control
#print axioms Principal251.Run.control
