import CriticalArc

/-!
Split the critical arc at zero and use integer coordinates for
its two halves. The floor of twice the scaled time identifies the
integer line and the selected half at once.
-/
noncomputable section
namespace Return251
open Finset Principal251
open Classical

def strip (r : ℝ) (d : ℤ) (y : ℝ) : Prop := d*r ≤ y ∧ y < (d+1)*r

variable {x r : ℝ} {p m z d : ℤ} {q : ℕ}

theorem line_exists (p : 0 < r) (y : ℝ) (d : ℤ) :
    ∃ t : ℤ, strip r d (y+t*r) := by
  refine ⟨d-⌊y/r⌋,?_⟩
  have h := (le_div_iff₀ p).mp (Int.floor_le (y/r))
  have v := (div_lt_iff₀ p).mp (Int.lt_floor_add_one (y/r))
  unfold strip
  push_cast
  constructor <;> linarith only [h,v]

theorem line_unique (p : 0 < r) {y : ℝ} {i j : ℤ}
    (h : strip r d (y+i*r)) (f : strip r d (y+j*r)) : i=j := by
  rcases lt_trichotomy i j with t|t|t
  · have a : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j by omega)
    linarith only [h.1,f.2,mul_le_mul_of_nonneg_right a p.le]
  · exact t
  have a : (j:ℝ)+1 ≤ i := by exact_mod_cast (show j+1 ≤ i by omega)
  linarith only [f.1,h.2,mul_le_mul_of_nonneg_right a p.le]

theorem Critical.half (g : Critical x r p q) (h : between x r m z) :
    ∃ d : ℤ, (d = -1 ∨ d = 0) ∧ level r m = 2*line p q m z + d ∧
      strip r d (m*x-z) := by
  rw [g.level_eq h]
  split_ifs with a
  · refine ⟨-1,Or.inl rfl,rfl,?_⟩
    simpa [strip] using And.intro h.1 a
  refine ⟨0,Or.inr rfl,rfl,?_⟩
  simpa [strip] using And.intro (not_lt.mp a) h.2

theorem Critical.of_half (g : Critical x r p q) (u : d = -1 ∨ d = 0)
    (h : strip r d (m*x-z)) :
    between x r m z ∧ level r m = 2*line p q m z + d := by
  unfold strip at h
  rcases u with e|e <;> subst d <;>
    simp only [Int.cast_zero,Int.cast_neg,Int.cast_one,neg_one_mul,neg_add_cancel,zero_mul,
      zero_add,one_mul] at h
  · have k : between x r m z := ⟨h.1,h.2.trans g.active⟩
    exact ⟨k,by rw [g.level_eq k,if_pos h.2]⟩
  have k : between x r m z := ⟨(neg_nonpos.mpr g.active.le).trans h.1,h.2⟩
  exact ⟨k,by rw [g.level_eq k,if_neg (not_lt.mpr h.1)]⟩

end Return251
#print axioms Return251.line_exists
#print axioms Return251.line_unique
#print axioms Return251.Critical.half
#print axioms Return251.Critical.of_half
