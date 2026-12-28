import TrueRatios

/-!
The smallest denominator compatible with the retained interval
for the prime series can be certified by a single adjacent pair.
The mediant proves optimality for that interval alone.
-/
noncomputable section
namespace Return251
open Finset Principal251
open Classical

open Remote251

def Boundary (W H Q : ℕ) (u v : Col) : Prop :=
  0 < u.2 ∧ 0 < v.2 ∧ u.2*v.1=u.1*v.2+1 ∧
    Q*u.1<W*u.2 ∧ (W+H)*v.2<Q*v.1 ∧
    W*(u.2+v.2) ≤ Q*(u.1+v.1) ∧ Q*(u.1+v.1) ≤ (W+H)*(u.2+v.2)

variable {W H Q b : ℕ} {u v : Col} {x : ℝ}

theorem Boundary.lower (e : Boundary W H Q u v) (h : Box x W H Q)
    (a : ℤ) (s : 0 < b) (f : x=(a:ℝ)/b) : u.2+v.2 ≤ b := by
  obtain ⟨p,q,d,l,t,_⟩ := e
  have y : (0:ℝ)<Q := Nat.cast_pos.mpr h.1
  apply Prior.farey_denominator p q d _ _ a b s f
  · rw [div_lt_iff₀ (by exact_mod_cast p)]
    apply lt_of_mul_lt_mul_left _ y.le
    have i : (Q:ℝ)*u.1<W*(u.2:ℝ) := by exact_mod_cast l
    linarith only [i,mul_le_mul_of_nonneg_right h.2.1 (Nat.cast_nonneg (α:=ℝ) u.2)]
  rw [lt_div_iff₀ (by exact_mod_cast q)]
  apply lt_of_mul_lt_mul_left _ y.le
  have i : ((W:ℝ)+H)*v.2<Q*(v.1:ℝ) := by exact_mod_cast t
  linarith only [i,mul_le_mul_of_nonneg_right h.2.2 (Nat.cast_nonneg (α:=ℝ) v.2)]

theorem Boundary.attained (e : Boundary W H Q u v) (p : 0 < Q) :
    Box ((u.1+(v.1:ℝ))/((u.2:ℝ)+v.2)) W H Q := by
  obtain ⟨a,_,_,_,_,l,t⟩ := e
  have k : (0:ℝ) < u.2 + (v.2:ℝ) := by positivity
  refine ⟨p,?_,?_⟩
  · rw [← mul_div_assoc,le_div_iff₀ k]
    exact_mod_cast l
  rw [← mul_div_assoc,div_le_iff₀ k]
  exact_mod_cast t

theorem Boundary.forces (e : Boundary W H Q u v) (h : Box x W H Q)
    (a : ℚ) (k : x=a) : u.2+v.2 ≤ a.den :=
  e.lower h a.num a.den_pos (by rw [k,Rat.cast_def])

end Return251
#print axioms Return251.Boundary.lower
#print axioms Return251.Boundary.attained
#print axioms Return251.Boundary.forces
