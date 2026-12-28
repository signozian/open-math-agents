import TwoPairs

/-!
Three powers are unnecessary when the endpoint heights are known.
A strictly changing strip has length bounded by the binary logarithm
of a constant times the geometric mean of its endpoint labels.
-/
noncomputable section
namespace Projective251
open Finset Remote251 Erase251 Zero251 Limit251 Average251 Interval251
open Classical

variable {n j : ℕ} {f : ℕ → Point}

theorem Strip.sharp (h : Strip f n j) (l : n+2 < j)
    (s : (f (n+1)).value < (f (n+2)).value) :
    4^(j-n-2) ≤ 385^2*sizeAt n*sizeAt (j-1) := by
  have left := (h.around le_rfl l s).1
  obtain ⟨F,g,a,b,c⟩ := start_frame n left s
  obtain ⟨_,x,y,_,z,_⟩ := h.follow g a b c left s (j-2) (by omega) (by omega)
  rw [show j-2+1=j-1 by omega] at x z
  rw [show j-2+2=j by omega] at y z
  have v := pair_divisor (Nat.lt_succ_self n) (by omega : n+1 < j-1)
    (by omega : j-1 < j) (Frame.preserves g a b x y)
  have i := (det_sign _ _).mpr left
  have k := (det_sign _ _).mpr z
  have p : (2:ℝ)^(2*(j-1)-2*(n+1)) ≤ (det (f n) (f (n+1)):ℝ)*det (f (j-1)) (f j) :=
    by exact_mod_cast Int.le_of_dvd (mul_pos i k) v
  have u := adjacent_cost h.large (h.ok n le_rfl (by omega)) (h.ok _ (by omega) (by omega))
  have t : 1000000000000 ≤ j-1 := h.large.trans (by omega)
  have r := adjacent_cost t (h.ok (j-1) (by omega) (by omega)) (h.ok _ (by omega) (by omega))
  rw [show j-1+1=j by omega] at r
  have w := p.trans (mul_le_mul u r (by exact_mod_cast k.le) (by unfold height;positivity))
  rw [show 2*(j-1)-2*(n+1)=2*(j-n-2) by omega,pow_mul,
    show (2:ℝ)^2=4 by norm_num] at w
  have e : (4:ℝ)^(j-n-2) ≤ 385^2*height n*height (j-1) := by linarith only [w]
  unfold height at e
  exact_mod_cast e

theorem Strip.sharp_equal (h : Strip f n j) (l : n+2 < j)
    (v : 385^2*sizeAt n*sizeAt (j-1) < 4^(j-n-2)) :
    (f (n+1)).value = (f (n+2)).value :=
  (h.weak (by omega) (by omega)).antisymm (le_of_not_gt (fun s => v.not_ge (h.sharp l s)))

theorem Strip.sharp_constant (h : Strip f n j) (v : 385^2*sizeAt n*sizeAt (j-1) < 4^(j-n-2))
    (i : ℕ) (l : n+1 ≤ i) (r : i < j) : (f i).value = (f (n+1)).value := by
  have step (t : ℕ) (u : n+1 ≤ t) (b : t+2 ≤ j) : (f t).value = (f (t+1)).value := by
    induction t,u using Nat.le_induction with
    | base => exact h.sharp_equal b v
    | succ t ht ih =>
      exact (h.weak (by omega) (by omega)).antisymm (le_of_not_gt
        (fun s => ((h.around (by omega : n ≤ t) b s).1).ne (ih (by omega))))
  induction i,l using Nat.le_induction with
  | base => rfl
  | succ i hi ih => exact (step i hi r).symm.trans (ih (by omega))

end Projective251
#print axioms Projective251.Strip.sharp
#print axioms Projective251.Strip.sharp_equal
#print axioms Projective251.Strip.sharp_constant
