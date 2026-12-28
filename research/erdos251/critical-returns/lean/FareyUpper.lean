import FareyResidual

/-!
Passing a negative error adds another hit just one critical
denominator later. Such a time cannot maximize the frequency,
and neither can any time without an open hit.
-/
noncomputable section
namespace Return251
open Finset Principal251
open Classical

variable {x r : ℝ} {p z : ℤ} {s q n : ℕ} {a : ℚ}

theorem negative_case (g : Critical x r p q) (e : x=a)
    (u : FareyTime a s) (h : 1/(a.den:ℝ)<r)
    (b : -r < (n:ℝ)*x-z) (d : (n:ℝ)*x-z < 0) :
    (openCount x r n:ℝ) < n*slope a s q r := by
  have k := g.pos
  have v : ((n+q:ℕ):ℝ)*x-(z+p:ℤ)=n*x-z+r := by
    push_cast
    linarith only [g.residual]
  have y : 0 ≤ ((n+q:ℕ):ℝ)*x-(z+p:ℤ) := by linarith only [v,b]
  have w : ((n+q:ℕ):ℝ)*x-(z+p:ℤ)<r := by linarith only [v,d]
  have j := (positive_case g e u h (by omega : 0 < n+q) y w).1
  have f : strictHit x r (n+q) := ⟨z+p,by rw [abs_of_nonneg y];exact w⟩
  have c : (openCount x r n:ℝ)+1 ≤ openCount x r (n+q) := by exact_mod_cast add_point g f
  rw [Nat.cast_add] at j
  linarith only [j,c,(slope_fits e g u h).2]

theorem farey_upper (g : Critical x r p q) (e : x=a)
    (u : FareyTime a s) (h : 1/(a.den:ℝ)<r) (M : ℕ) :
    (openCount x r M:ℝ) ≤ M*slope a s q r ∧
      (0 < M → (openCount x r M:ℝ)=M*slope a s q r → s ∣ M ∧ M < a.den) := by
  induction M with
  | zero => simp [openCount]
  | succ n ih =>
    have k : 0 < n+1 := Nat.succ_pos n
    by_cases f : strictHit x r (n+1)
    · obtain ⟨z,l⟩ := f
      obtain ⟨w,y⟩ := abs_lt.mp l
      rcases lt_or_ge ((↑(n+1:ℕ):ℝ)*x-z) 0 with d|d
      · have v := negative_case g e u h w d
        exact ⟨v.le,fun _ b => (v.ne b).elim⟩
      obtain ⟨v,a⟩ := positive_case g e u h k d y
      exact ⟨v,fun _ => a⟩
    have b : (openCount x r (n+1):ℝ) < ((n+1:ℕ):ℝ)*slope a s q r := by
      rw [omit_last k f,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
      linarith only [ih.1,(slope_fits e g u h).1]
    exact ⟨b.le,fun _ a => (b.ne a).elim⟩

end Return251
#print axioms Return251.negative_case
#print axioms Return251.farey_upper
