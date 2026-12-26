import WeightedInterval

/-!
A fixed number of omissions gives a uniform margin from the
integer grid under irrationality. Removing the last omission gives
an induction that requires no quantitative irrationality measure.
-/
noncomputable section
namespace Zero251
open Finset Filter Erase251 Remote251

variable {A : Finset ℕ} {m n r d : ℕ}

theorem stable_end (a : A ⊆ range n) (b : A ⊆ range m) :
    front A n = front A m := by
  have u (j : ℕ) (s : A ⊆ range j) (l : j ≤ max n m) :
      front A (max n m) = front A j :=
    unchanged l (fun i h _ v => (mem_range.mp (s v)).not_ge h)
  exact (u _ a (le_max_left ..)).symm.trans (u _ b (le_max_right ..))

theorem every_front (hd : 0 < d) (hx : Irrational classicalTotal)
    (A : Finset ℕ) (m : ℕ) : Irrational ((d:ℝ)*front A m) := by
  have s : Irrational (T m) := by
    rw [T,← classicalTotal_eq]
    exact_mod_cast (hx.natCast_mul (m := 2^m) (by positivity)).sub_natCast (pre m)
  have y : Irrational (((2^(kept A m):ℕ):ℝ)*front A m) := by
    have z : ((2^(kept A m):ℕ):ℝ)*front A m = (closed A m:ℝ)+T m := by
      rw [front]
      push_cast
      field_simp
    rw [z]
    exact s.natCast_add _
  exact (Irrational.of_natCast_mul _ y).natCast_mul hd.ne'

theorem late_bound (h : A.card ≤ r) (i : ℕ) :
    G i / 2^(kept A i) ≤ 2^r*(G i/2^i) := by
  have q := size_eq A i
  have p := (card_le_card (inter_subset_right (s₁ := range i) (s₂ := A))).trans h
  have b : (2:ℝ)^i ≤ 2^r * 2^(kept A i) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have t := mul_le_mul_of_nonneg_left b (G_nonneg i)
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [t]

theorem removal (a : A ⊆ range m) (h : A.Nonempty) :
    let i := A.max' h
    front A m = front (A.erase i) i + G i / 2^(kept A i) ∧ A.erase i ⊆ range i := by
  let i := A.max' h
  have v : i ∈ A := A.max'_mem h
  have b : i < m := mem_range.mp (a v)
  have s : A ⊆ range (i+1) := fun _ e => mem_range.mpr (Nat.lt_succ_of_le (A.le_max' _ e))
  have l : front A i = front (A.erase i) i :=
    before fun j hj => by rw [mem_erase]; simp [hj.ne]
  refine ⟨(stable_end a s).trans ((jumped v).trans ?_),?_⟩
  · rw [l]
  · intro j hj
    obtain ⟨e,c⟩ := mem_erase.mp hj
    exact mem_range.mpr ((A.le_max' j c).lt_of_ne e)

theorem small_late (d r : ℕ) :
    Tendsto (fun i : ℕ => (d:ℝ)*(2^r*(G i/2^i))) atTop (nhds 0) := by
  have h : Tendsto (fun i : ℕ => G i / 2^i) atTop (nhds 0) := by
    have p := single_limit.sub_const classicalTotal
    simpa only [single,add_sub_cancel_left,sub_self] using p
  simpa only [mul_zero] using (h.const_mul ((2:ℝ)^r)).const_mul (d:ℝ)

end Zero251
#print axioms Zero251.every_front
#print axioms Zero251.removal
#print axioms Zero251.small_late
