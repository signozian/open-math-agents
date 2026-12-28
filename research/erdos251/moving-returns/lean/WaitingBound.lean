import PathCheck
import OrbitBox

/-!
An explicit short return supplies the opposite inequality for
a selected path. The guard covers the whole infinite series.
-/
noncomputable section
namespace Parity251
open Finset
open Classical

open Principal251

def smallCut : ℝ := 499994/1000000

def Low (n h : ℕ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ q ≤ h ∧ ∃ a : ℤ, (h:ℝ) * |(q:ℝ)*phase n-a| < smallCut

theorem endpoint_low {x : ℝ} {h m a t w : ℕ} (f : 0 < m)
    (l : (t:ℝ)+m*(a:ℝ) ≤ m*x) (u : (m:ℝ)*x ≤ t+w+m*(a:ℝ))
    (z : t+w < m)
    (g : 1000000*h*min (t+w) (m-t) < 499994*m) :
    ∃ b : ℤ, (h:ℝ)*|x-b| < smallCut := by
  have p : (0:ℝ) < m := by exact_mod_cast f
  have r : (0:ℝ) ≤ t := by positivity
  have v : (t:ℝ)+w < m := by exact_mod_cast z
  unfold smallCut
  rcases le_total (t+w) (m-t) with y|y
  · rw [min_eq_left y] at g
    have k : (1000000:ℝ)*h*(t+(w:ℝ)) < 499994*m := by exact_mod_cast g
    refine ⟨a,?_⟩
    rw [Int.cast_natCast,abs_of_nonneg (sub_nonneg.mpr
      ((mul_le_mul_iff_right₀ p).mp (by linarith only [l,r])))]
    apply (mul_lt_mul_iff_right₀ p).mp
    linarith only [k,mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α:=ℝ) h)]
  · rw [min_eq_right y] at g
    have k := (Nat.cast_lt (α:=ℝ)).mpr g
    rw [Nat.cast_mul,Nat.cast_sub (by omega : t ≤ m)] at k
    push_cast at k
    refine ⟨(a:ℤ)+1,?_⟩
    rw [Int.cast_add,Int.cast_natCast,Int.cast_one,abs_of_nonpos
      (sub_nonpos.mpr ((mul_le_mul_iff_right₀ p).mp (by linarith only [u,v])))]
    apply (mul_lt_mul_iff_right₀ p).mp
    linarith only [k,mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) h)]

theorem upper_return {n h q : ℕ} (v : upperOK n h q) : Low n h := by
  obtain ⟨i,_,p,w,r,g⟩ := v
  let m := modulus n
  let t := q*literal%m
  let a := q*literal/m
  have f : t+m*a=q*literal := Nat.mod_add_div _ _
  have y : (t:ℝ)+m*(a:ℝ)=q*(literal:ℝ) := by exact_mod_cast f
  have e := orbit_box i
  change Box (phase n) literal (2^38) m at e
  obtain ⟨u,l,b⟩ := e
  have c : (0:ℝ) ≤ q := by positivity
  refine ⟨q,p,w,endpoint_low (a:=a) (t:=t) (w:=q*2^38) u ?_ ?_ r g⟩
  · linarith only [y,mul_le_mul_of_nonneg_left l c]
  · rw [Nat.cast_mul q]
    linarith only [y,mul_le_mul_of_nonneg_left b c]

end Parity251
#print axioms Parity251.endpoint_low
#print axioms Parity251.upper_return
