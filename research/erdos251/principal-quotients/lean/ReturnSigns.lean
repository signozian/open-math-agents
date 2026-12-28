import ReturnMax

/-!
A single unimodular pair identifies the exact maximum over all
positive lengths. The two inequalities for the final residual place
one and two copies inside the arc, and three copies outside it.
-/
noncomputable section
namespace Principal251
open Finset
open Classical

variable {x r : ℝ} {u v : Col}

theorem no_integer_between (x r : ℝ) (a : ℤ)
    (l : r < x-a) (h : x-a < 1-r) : ¬inside x r := by
  rintro ⟨z,k⟩
  obtain ⟨b,c⟩ := abs_le.mp k
  rcases le_or_gt z a with e|e
  · have v : (z:ℝ) ≤ a := by exact_mod_cast e
    linarith only [v,c,l]
  have f : (a:ℝ)+1 ≤ z := by exact_mod_cast (show a+1 ≤ z by omega)
  linarith only [h,b,f]

theorem maximum_from_signs (p : 0 < v.2) (h : Unity u v)
    (l : 0 < r) (s : r ≤ 1/4) (a : err x u < -(2*r))
    (b : r < 3*err x v) (c : 2*err x v ≤ r) : SharpZero x r v.2 := by
  have f : 0 < err x v := by linarith only [l,b]
  have g : err x u < 0 := by linarith only [l,a]
  have t : Straddle x u v := by
    refine ⟨mul_neg_of_neg_of_pos g f,?_⟩
    rw [abs_of_pos f,abs_of_neg g]
    linarith only [a,c,l]
  have z : Isolated x r v.2 := by
    rintro i k m ⟨j,d⟩
    have w := (h.best t k m j).trans d
    rw [abs_of_neg g] at w
    linarith only [w,a]
  apply z.maximum p l.le
  · refine ⟨v.1,?_⟩
    rw [Int.cast_natCast,← err,abs_of_pos f]
    linarith only [c,f]
  · refine ⟨2*(v.1:ℤ),?_⟩
    push_cast
    rw [abs_le]
    unfold err at f c
    constructor <;> linarith only [l,f,c]
  apply no_integer_between _ _ (3*(v.1:ℤ))
  all_goals
    push_cast
    unfold err at b c
    linarith only [s,b,c]

end Principal251
#print axioms Principal251.no_integer_between
#print axioms Principal251.maximum_from_signs
