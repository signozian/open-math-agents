import AdmissibleEdge

/-!
Exact cross-ratio preservation on any four consecutive
approximants for which the band has no hit. All of the
perturbation estimates enter only via half_integer.
-/
noncomputable section
namespace Projective251
open Finset Remote251 Erase251 Zero251 Limit251 Average251 Interval251
open Classical

def sameRatio (x y z w a b c d : ℝ) : Prop :=
  (y-x)*(w-z)*((c-a)*(d-b)) = (z-x)*(w-y)*((b-a)*(d-c))

variable {n : ℕ} {a b c d : Point}

theorem cleared_four (h : 1000000000000 ≤ n) (x : a.tracks n)
    (y : b.tracks (n+1)) (z : c.tracks (n+2)) (w : d.tracks (n+3)) :
    wordDelta n n (n+1)*wordDelta n (n+2) (n+3)*(det a c*det b d) =
      wordDelta n n (n+2)*wordDelta n (n+1) (n+3)*(det a b*det c d) := by
  have p : Link n n (n+1) a b := ⟨le_rfl,by omega,by omega,x,y⟩
  have q : Link n (n+2) (n+3) c d := ⟨by omega,le_rfl,by omega,z,w⟩
  have r : Link n n (n+2) a c := ⟨le_rfl,by omega,by omega,x,z⟩
  have s : Link n (n+1) (n+3) b d := ⟨by omega,le_rfl,by omega,y,w⟩
  have u := half_integer (late_height h) p.word q.word (r.product s)
  have v := half_integer (late_height h) r.word s.word (p.product q)
  apply exact_product u v
  rw [delta_eval (by omega) (by omega),delta_eval (by omega) (by omega),
    delta_eval (by omega) (by omega),delta_eval (by omega) (by omega)]
  unfold edge
  ac_rfl

theorem four_rows (h : 1000000000000 ≤ n) (x : a.tracks n)
    (y : b.tracks (n+1)) (z : c.tracks (n+2)) (w : d.tracks (n+3)) :
    sameRatio (refSum n) (refSum (n+1)) (refSum (n+2)) (refSum (n+3))
        a.value b.value c.value d.value := by
  have e := congrArg (Int.cast (R:=ℝ)) (cleared_four h x y z w)
  simp only [Int.cast_mul,det_eval] at e
  rw [delta_eval (by omega) (by omega),delta_eval (by omega) (by omega),
    delta_eval (by omega) (by omega),delta_eval (by omega) (by omega)] at e
  have f := scale_pos n
  have p := a.pos
  have q := b.pos
  have r := c.pos
  have s := d.pos
  unfold sameRatio
  apply mul_left_cancel₀ (by positivity :
    scale n*scale n*a.q*b.q*c.q*d.q ≠ (0:ℝ))
  exact Eq.trans (by ac_rfl) (e.trans (by ac_rfl))

end Projective251
#print axioms Projective251.cleared_four
#print axioms Projective251.four_rows
