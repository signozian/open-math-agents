import ArcShift

/-!
A finite exact discrepancy sandwich using translations of the
interval endpoints and translations around the unit circle.
-/
noncomputable section
namespace Projective251
open Finset Remote251 Erase251 Zero251 Limit251 Average251 Interval251
open Classical

variable {x u r : ℝ} {M h K A B : ℤ}

theorem Dense.ceiling (p : Dense x u h) (s : 0 < K) (l : 0 ≤ h) (b : 2*h ≤ M)
    (a : 0 ≤ A) (z : A ≤ K) (w : 2*(K:ℝ)*(r+u)=A) (L : ℤ) (y : ℝ) :
    (K:ℝ)*(visits (Ico L (L+M)) x y r).card ≤ ((M:ℝ)+2*h)*A := by
  have c := sum_le_sum (s:=Ico 0 K) (fun i _ =>
    Nat.cast_le (α:=ℝ) |>.mpr (p.up L M y (i/(K:ℝ)) r))
  rw [sum_const,nsmul_eq_mul,int_length s.le,arc_sum _ _ _ s a z w,
    int_length (by omega : L-h ≤ L+M+h)] at c
  push_cast at c
  linarith only [c]

theorem Dense.floor (p : Dense x u h) (s : 0 < K) (b : 2*h ≤ M)
    (a : 0 ≤ B) (z : B ≤ K) (w : 2*(K:ℝ)*(r-u)=B) (L : ℤ) (y : ℝ) :
    ((M:ℝ)-2*h)*B ≤ (K:ℝ)*(visits (Ico L (L+M)) x y r).card := by
  have c := sum_le_sum (s:=Ico 0 K) (fun i _ =>
    Nat.cast_le (α:=ℝ) |>.mpr (p.down L M y (i/(K:ℝ)) r))
  rw [sum_const,nsmul_eq_mul,int_length s.le,arc_sum _ _ _ s a z w,
    int_length (by omega : L+h ≤ L+M-h)] at c
  push_cast at c
  linarith only [c]

end Projective251
#print axioms Projective251.Dense.ceiling
#print axioms Projective251.Dense.floor
