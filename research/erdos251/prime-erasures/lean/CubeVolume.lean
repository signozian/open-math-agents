import Mathlib.Tactic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
Thicken each integer vector to a half-open unit cube. Under any
real square matrix the union has volume equal to the number of
vectors times the absolute determinant, including singular matrices.
-/
noncomputable section
namespace Erase251
open MeasureTheory Set

variable {n : ℕ}

def cube (x : Fin n → ℤ) : Set (Fin n → ℝ) :=
  Set.univ.pi fun i => Ico (x i:ℝ) ((x i:ℝ)+1)

theorem cube_meas (x : Fin n → ℤ) : MeasurableSet (cube x) :=
  (measurableSet_pi (Set.to_countable _)).mpr (Or.inl (fun _ _ => measurableSet_Ico))

theorem cube_vol (x : Fin n → ℤ) : volume (cube x) = 1 := by
  unfold cube
  rw [Real.volume_pi_Ico (a := fun i => (x i:ℝ)) (b := fun i => (x i:ℝ)+1)]
  simp

theorem floor_cube {x : Fin n → ℤ} {t : Fin n → ℝ} (h : t ∈ cube x) (i : Fin n) :
    ⌊t i⌋ = x i :=
  Int.floor_eq_iff.mpr (h i (mem_univ i))

theorem disjoint_cubes (F : Finset (Fin n → ℤ)) :
    (F : Set (Fin n → ℤ)).PairwiseDisjoint cube := by
  intro x _ y _ ne
  rw [Function.onFun,Set.disjoint_left]
  intro t a b
  exact ne (funext fun i => (floor_cube a i).symm.trans (floor_cube b i))

def thick (F : Finset (Fin n → ℤ)) := ⋃ x ∈ F, cube x

theorem thick_vol (F : Finset (Fin n → ℤ)) : volume (thick F) = F.card := by
  unfold thick
  rw [measure_biUnion_finset (disjoint_cubes F) (fun x _ => cube_meas x)]
  simp [cube_vol]

theorem image_vol (M : Matrix (Fin n) (Fin n) ℝ) (F : Finset (Fin n → ℤ)) :
    (volume (M.toLin' '' thick F)).toReal = |M.det| * F.card := by
  rw [Measure.addHaar_image_linearMap,LinearMap.det_toLin',thick_vol,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _),ENNReal.toReal_natCast]

end Erase251
#print axioms Erase251.disjoint_cubes
#print axioms Erase251.image_vol
