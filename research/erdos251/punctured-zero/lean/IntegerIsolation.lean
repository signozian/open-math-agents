import CollapseCode

/-!
Closeness to an integral point becomes equality in two stages.
The first stage isolates a fixed real among integer translates.
The second works after multiplication by the original denominator.
-/
noncomputable section
namespace Info251
open Remote251 Zero251 Filter

theorem cast_zero {v : ℤ} (b : |(v:ℝ)| < 1) : v = 0 := by
  have z : |v| < (1:ℤ) := by exact_mod_cast b
  have := abs_lt.mp z
  omega

theorem integer_isolation (x : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ z : ℤ, |x-z| < ε → x = z := by
  by_cases g : ∃ z : ℤ, x = z
  · obtain ⟨q,rfl⟩ := g
    refine ⟨1,by norm_num,le_rfl,?_⟩
    intro z h
    have e : q-z = 0 := cast_zero (by rwa [Int.cast_sub])
    rw [sub_eq_zero.mp e]
  · have m : 0 < margin x := by
      exact lt_min (sub_pos.mpr ((Int.floor_le x).lt_of_ne (fun e => g ⟨_,e.symm⟩)))
        (sub_pos.mpr (Int.lt_floor_add_one x))
    refine ⟨min (margin x) 1, lt_min m (by norm_num), min_le_right ..,?_⟩
    intro z h
    exact False.elim ((away x z).not_gt (h.trans_le (min_le_left ..)))

theorem center_isolation {d : ℕ} (hd : 0 < d) (grid : Grid d) (i h : ℕ) (z : ℤ)
    (b : |(d:ℝ)*(z-collapse i h)| < 1) : (z:ℝ) = collapse i h := by
  obtain ⟨q,hq⟩ := grid
  obtain ⟨u,hu⟩ := integral_at_cut hq i
  obtain ⟨v,hv⟩ := integral_at_cut hq (i+1+h)
  have e : (d:ℝ)*(z-collapse i h) = (((d:ℤ)*z-2*u+v:ℤ):ℝ) := by
    rw [collapse]
    push_cast
    rw [← hu,← hv]
    ring
  rw [e] at b
  rw [cast_zero b,Int.cast_zero] at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (by positivity))

def scale (i d : ℕ) : ℝ := 8*d*cap (3*i)*radius i

theorem scale_small (d : ℕ) :
    Tendsto (fun i => scale i d) atTop (nhds 0) := by
  have t := (loss_limit d).const_mul (36:ℝ)
  rw [mul_zero] at t
  refine squeeze_zero (fun i => mul_nonneg (by positivity) (radius_pos _).le) ?_ t
  intro i
  unfold scale loss
  rw [← mul_assoc (36:ℝ)]
  apply mul_le_mul_of_nonneg_right _ (radius_pos i).le
  have r : (cap (3*i):ℝ) ≤ 9*cap i := by
    unfold cap
    push_cast
    nlinarith [Nat.cast_nonneg (α:=ℝ) i]
  linarith only [mul_le_mul_of_nonneg_left r (Nat.cast_nonneg (α:=ℝ) d)]

end Info251
#print axioms Info251.integer_isolation
#print axioms Info251.center_isolation
#print axioms Info251.scale_small
