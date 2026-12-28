import LinePoint

/-!
The half-open hits on a positive initial segment occupy every
positive level below the last one. Only the last level can be missing.
-/
noncomputable section
namespace Return251
open Finset Principal251
open Classical

def halfSet (x r : ℝ) (M : ℕ) : Finset ℕ :=
  (Icc 1 M).filter (fun n : ℕ => touched x r n)

def number (r : ℝ) (M : ℕ) := (level r M).toNat

variable {x r : ℝ} {p : ℤ} {q M n : ℕ}

theorem level_zero (r : ℝ) : level r 0 = 0 := by simp [level]

theorem Critical.level_mono (g : Critical x r p q) : Monotone (level r) := by
  intro m n h
  apply Int.floor_mono
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast h)
    (by norm_num)) g.active.le

theorem Critical.origin (g : Critical x r p q) : touched x r 0 := by
  refine ⟨0,?_⟩
  simp [between,g.active,g.active.le]

theorem Critical.positive (g : Critical x r p q) (n : ℕ)
    (l : 0 < n) (h : touched x r n) : 0 < level r n := by
  have d : 0 ≤ (n:ℤ) := by simp
  have e := g.level_mono d
  rw [level_zero] at e
  refine lt_of_le_of_ne e ?_
  intro v
  have s := g.injective g.origin h ((level_zero r).trans v)
  omega

theorem Critical.card (g : Critical x r p q) (M : ℕ) :
    (halfSet x r M).card ≤ number r M ∧
    number r M ≤ (halfSet x r M).card + 1 := by
  let f : ℕ → ℤ := fun n => level r n
  let F := halfSet x r M
  have u : Set.InjOn f ↑F := by
    intro i hi j hj e
    exact Int.ofNat_injective (g.injective (mem_filter.mp hi).2 (mem_filter.mp hj).2 e)
  have k : F.image f ⊆ Icc (1:ℤ) (level r M) := by
    intro a h
    obtain ⟨i,b,rfl⟩ := mem_image.mp h
    obtain ⟨z,d⟩ := mem_filter.mp b
    obtain ⟨l,t⟩ := mem_Icc.mp z
    exact mem_Icc.mpr ⟨g.positive i l d,g.level_mono (by exact_mod_cast t)⟩
  have d : Ico (1:ℤ) (level r M) ⊆ F.image f := by
    intro a h
    obtain ⟨l,t⟩ := mem_Ico.mp h
    obtain ⟨m,z,e⟩ := g.onto a
    have v : 0 < m := by
      by_contra! b
      have y := g.level_mono b
      rw [e,level_zero] at y
      omega
    have c : m < M := by
      by_contra! b
      have y := g.level_mono b
      rw [e] at y
      omega
    apply mem_image.mpr
    refine ⟨m.toNat,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩,?_⟩
    · rwa [Int.toNat_of_nonneg v.le]
    unfold f
    rwa [Int.toNat_of_nonneg v.le]
  have b := card_le_card k
  have y := card_le_card d
  rw [card_image_of_injOn u,Int.card_Icc] at b
  rw [card_image_of_injOn u,Int.card_Ico] at y
  change F.card ≤ (level r M).toNat ∧ (level r M).toNat ≤ F.card+1
  omega

end Return251
#print axioms Return251.level_zero
#print axioms Return251.Critical.level_mono
#print axioms Return251.Critical.origin
#print axioms Return251.Critical.positive
#print axioms Return251.Critical.card
