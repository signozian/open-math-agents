import Remote

/-!
A sequence of nonintegers with a noninteger limit has a uniform
positive distance from the integer lattice. All points are tested
against the same lattice.
-/
noncomputable section
namespace Zero251
open Filter

def margin (x : ℝ) := min (x - ⌊x⌋) ((⌊x⌋:ℝ)+1-x)

theorem margin_positive {x : ℝ} (h : Irrational x) : 0 < margin x := by
  exact lt_min (sub_pos.mpr ((Int.floor_le x).lt_of_ne (h.ne_int _).symm))
    (sub_pos.mpr (Int.lt_floor_add_one x))

theorem away (x : ℝ) (z : ℤ) : margin x ≤ |x-z| := by
  unfold margin
  by_cases h : z ≤ ⌊x⌋
  · exact (min_le_left _ _).trans
      ((sub_le_sub_left (Int.cast_le.mpr h) x).trans (le_abs_self _))
  · have u : (⌊x⌋:ℝ)+1 ≤ z := by exact_mod_cast (show ⌊x⌋+1 ≤ z by omega)
    have e : (⌊x⌋:ℝ)+1-x ≤ -(x-z) := by linarith only [u]
    exact (min_le_right _ _).trans (e.trans (neg_le_abs _))

theorem uniform_margin {x : ℝ} {f : ℕ → ℝ} (h : Tendsto f atTop (nhds x))
    (hx : Irrational x) (hf : ∀ i, Irrational (f i)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i (z : ℤ), ε ≤ |f i - z| := by
  have p := margin_positive hx
  obtain ⟨N,close⟩ := Metric.tendsto_atTop.mp h (margin x/2) (by positivity)
  obtain ⟨j,_,best⟩ := Finset.exists_min_image (Finset.range (N+1))
    (fun i => margin (f i)) ⟨0,Finset.mem_range.mpr (by omega)⟩
  refine ⟨min (margin x/2) (margin (f j)),lt_min (by positivity)
    (margin_positive (hf j)),?_⟩
  intro i z
  by_cases hi : i < N
  · exact (min_le_right _ _).trans ((best i (Finset.mem_range.mpr (by omega))).trans
      (away (f i) z))
  · have ne := close i (by omega)
    rw [Real.dist_eq,abs_sub_comm] at ne
    have t := (away x z).trans (abs_sub_le x (f i) z)
    exact (min_le_left _ _).trans (by linarith only [ne,t])

end Zero251
#print axioms Zero251.uniform_margin
