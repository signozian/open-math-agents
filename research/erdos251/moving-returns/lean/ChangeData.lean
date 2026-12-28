import AlternateJump

/-!
Record the two positive factors and the odd coefficient between
two consecutive changes. Derive the inequality needed at every
intermediate height covered by the original error budget.
-/
noncomputable section
namespace Parity251
open Finset
open Classical

def Small (z : ℤ) := z=1 ∨ z=2 ∨ z=4

structure Change (T : Trace) (i j : ℕ) where
  b : ℤ
  c : ℤ
  k : ℤ
  stepB : Small b
  stepC : Small c
  advance : (j:ℤ) ≤ (i:ℤ)+1+b/2+c/2
  left : T.jump i
  right : T.jump j
  order : i < j
  shrink : T.Q (i+1)=b*T.Q j
  expand : T.E j=c*T.E (i+1)
  odd : Odd k
  move : 2*c*(T.Q (j+1)-T.Q (i+1))=T.Q i-k*T.Q j

def Trace.atChange (T : Trace) (n : ℕ) :
    Change T (T.indices n) (T.indices (n+1)) := by
  have i := T.at_index n
  have j := T.at_index (n+1)
  have g := T.index_step n
  apply Classical.choice
  obtain ⟨b,c,d,e,l,x,y,z⟩ := T.small_factors i j g (T.between n)
  obtain ⟨a,p,s⟩ := Trace.coefficient i j z (by omega) x y
  refine ⟨⟨b,c,2*b*c-a,d,e,l,i,j,g,x,z,?_,?_⟩⟩
  · exact Int.not_even_iff_odd.mp (by
      intro u
      apply Int.not_even_iff_odd.mpr p
      rw [← sub_sub_cancel (2*b*c) a]
      exact ((even_two.mul_right _).mul_right _).sub u)
  · rw [x]
    linarith only [s]

namespace Change
variable {T : Trace} {i j : ℕ} (d : Change T i j)

theorem bpos : 0<d.b := by have := d.stepB;unfold Small at this;omega

theorem cpos : 0<d.c := by have := d.stepC;unfold Small at this;omega

theorem error : T.D j=d.c*T.D (i+1) := by
  change |T.E j| = (d.c:ℝ) * |T.E (i+1)|
  rw [d.expand,abs_mul,abs_of_pos (by exact_mod_cast d.cpos : (0:ℝ)<d.c)]

theorem sharp {h : ℕ} (v : h ≤ i+5) :
    49*d.c*T.H h < 44*d.c*T.Q (i+1) + 22*T.Q i := by
  have u : h ≤ j+5 := by have := d.order;omega
  have w : (0:ℝ)<d.c := by exact_mod_cast d.cpos
  have a : (0:ℝ)<T.Q (i+1) := by exact_mod_cast T.qpos _
  have b : (0:ℝ)<T.Q i := by exact_mod_cast T.qpos _
  have l := mul_lt_mul_of_pos_left (T.cost v) (mul_pos w a)
  have f := T.cost u
  rw [d.error] at f
  have r := mul_lt_mul_of_pos_left f b
  have e := congrArg (fun x : ℝ => 49*d.c*T.H h*x) (T.balance i d.left)
  exact_mod_cast (show (49:ℝ)*d.c*T.H h < 44*d.c*T.Q (i+1)+22*T.Q i by
    linarith only [l,r,e])

end Change

end Parity251
#print axioms Parity251.Trace.atChange
#print axioms Parity251.Change.bpos
#print axioms Parity251.Change.cpos
#print axioms Parity251.Change.error
#print axioms Parity251.Change.sharp
