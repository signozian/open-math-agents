import StoppingEnvelope

/-!
An overlapping finite cover suffices. A mask stopping before reaching
the prescribed keep count is bounded by the full prefix polynomial.
-/
noncomputable section
namespace Average251
open Finset Remote251 Erase251 Zero251 Limit251
open Classical

theorem collect {X Y : Type*} (F : Finset X) (I : Finset Y)
    (w : X → ℝ) (p : ∀ x ∈ F, 0 ≤ w x)
    (P : Y → X → Prop) [∀ i, DecidablePred (P i)]
    (cover : ∀ x ∈ F, ∃ i ∈ I, P i x) :
    (∑ x ∈ F, w x) ≤ ∑ i ∈ I, ∑ x ∈ F with P i x, w x := by
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro x hx
  obtain ⟨i,hi,z⟩ := cover x hx
  have v : ∀ j ∈ I, 0 ≤ if P j x then w x else 0 := fun _ _ => by
    split
    · exact p x hx
    · exact le_refl _
  simpa only [if_pos z] using single_le_sum v hi

variable {n t i : ℕ} {F : Finset (Finset ℕ)} {C : Finset ℝ}

theorem reaches (A : Finset ℕ) (h : t ≤ kept A n) :
    ∃ i ∈ range (n+1), kept A i = t := by
  induction n with
  | zero =>
    simp only [kept] at h
    exact ⟨0,mem_range.mpr (by omega),by simp [kept,show t=0 by omega]⟩
  | succ n ih =>
    rcases h.eq_or_lt with e | l
    · exact ⟨n+1,mem_range.mpr (by omega),e.symm⟩
    · have w : t ≤ kept A n := by
        rw [kept] at l
        split at l <;> omega
      obtain ⟨i,hi,e⟩ := ih w
      exact ⟨i,range_mono (Nat.le_succ _) hi,e⟩

theorem unfinished (h : 32 ≤ n) (t : ℕ) (inside : Fits n F C) :
    (∑ A ∈ F with kept A n < t, weight (refSum n) A) ≤ 16*(4/3)^t := by
  have a := keep_cut (F:=F.filter fun A => kept A n < t) (t:=t)
    h le_rfl (by norm_num : (0:ℝ)<3/4) (by norm_num)
    (fun A ha => ⟨(inside A (mem_filter.mp ha).1).1,(mem_filter.mp ha).2.le⟩)
  apply a.trans
  rw [show (1:ℝ)/(3/4) = 4/3 by norm_num,mul_comm]
  exact mul_le_mul_of_nonneg_right (part_three h le_rfl) (by positivity)

theorem one_row (h : 32 ≤ n) (l : i ≤ n) (u : 8 ≤ t)
    (sep : apart C (2^t)) (inside : Fits n F C) :
    (∑ A ∈ F with kept A i = t, weight (refSum n) A) ≤ rowCap i t := by
  apply (kept_family h l sep inside).trans
  have r (E : Finset ℕ) (he : E ∈ roots i t) : E ⊆ range i ∧ kept E i ≤ t :=
    ⟨mem_powerset.mp (mem_filter.mp he).1,(mem_filter.mp he).2.le⟩
  rcases le_total i (3*t) with a|a
  · have b := keep_cut h l (by norm_num : (0:ℝ)<3/4) (by norm_num) r
    have c := b.trans (mul_le_mul_of_nonneg_left (part_three h l) (by positivity))
    rw [show (1:ℝ)/(3/4) = 4/3 by norm_num] at c
    apply le_trans (mul_le_mul_of_nonneg_right c (size_pos i))
    rw [rowCap,Nat.sub_eq_zero_of_le a,pow_zero,mul_one,roof]
    have z := mul_le_mul_of_nonneg_right (early_size u a) (by positivity : 0 ≤ (4/3:ℝ)^t)
    linarith only [z,mul_nonneg (size_pos i) (by positivity : 0 ≤ (4/3:ℝ)^t)]
  · have b := keep_cut h l (by norm_num : (0:ℝ)<1/2) (by norm_num) r
    have c := b.trans (mul_le_mul_of_nonneg_left (part_two h l) (by positivity))
    rw [show (1:ℝ)/(1/2) = 2 by norm_num] at c
    exact (mul_le_mul_of_nonneg_right c (size_pos i)).trans (late_size u a)

end Average251
#print axioms Average251.collect
#print axioms Average251.reaches
#print axioms Average251.unfinished
#print axioms Average251.one_row
