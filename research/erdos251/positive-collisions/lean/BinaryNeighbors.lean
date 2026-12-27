import BillionWindow

/-!
Two powers of two applied to an irrational number give distinct
fractional parts. A finite partition finds a small signed difference
with the sign and the two exponents chosen at the same time.
-/
noncomputable section
namespace Collision251
open Finset Filter

def diff (x : ℝ) (i j : ℕ) (z : ℤ) : ℝ := (2^i-2^j)*x-z

def frac (x : ℝ) (j : ℕ) := Int.fract ((2:ℝ)^j*x)

theorem frac_diff (x : ℝ) (i j : ℕ) :
    diff x i j (⌊(2:ℝ)^i*x⌋-⌊(2:ℝ)^j*x⌋) = frac x i-frac x j := by
  unfold diff frac
  rw [← Int.self_sub_floor,← Int.self_sub_floor,Int.cast_sub]
  ring

theorem distinct {x : ℝ} (irr : Irrational x) : Function.Injective (frac x) := by
  intro i j h
  by_contra ne
  have p : (2:ℤ)^i-2^j≠0 := by
    intro g
    apply ne
    exact Nat.pow_right_injective (by decide : 2 ≤ 2)
      (by exact_mod_cast sub_eq_zero.mp g)
  apply (irr.intCast_mul p).ne_int (⌊(2:ℝ)^i*x⌋-⌊(2:ℝ)^j*x⌋)
  have t := frac_diff x i j
  rw [h,sub_self,diff] at t
  rw [Int.cast_sub,Int.cast_pow,Int.cast_pow,Int.cast_ofNat]
  exact sub_eq_zero.mp t

def bin (x : ℝ) (m : ℕ) (p : 0 < m) (i : ℕ) : Fin m := by
  have h : 0 ≤ frac x i := Int.fract_nonneg _
  refine ⟨⌊(m:ℝ)*frac x i⌋₊, (Nat.floor_lt (by positivity)).mpr ?_⟩
  exact mul_lt_of_lt_one_right (by positivity) (Int.fract_lt_one _)

theorem bin_gap {x : ℝ} {m i j : ℕ} {p : 0 < m}
    (eq : bin x m p i = bin x m p j) (l : frac x j < frac x i) :
    ∃ z : ℤ, 0 < diff x i j z ∧ m*diff x i j z < 1 := by
  refine ⟨⌊(2:ℝ)^i*x⌋-⌊(2:ℝ)^j*x⌋,?_⟩
  rw [frac_diff]
  have f : ⌊(m:ℝ)*frac x i⌋₊=⌊(m:ℝ)*frac x j⌋₊ := congrArg Fin.val eq
  have a := Nat.lt_floor_add_one ((m:ℝ)*frac x i)
  rw [f] at a
  have b := Nat.floor_le (show 0 ≤ (m:ℝ)*frac x j from
    mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _))
  exact ⟨sub_pos.mpr l,by linarith only [a,b]⟩

theorem close_pair {x : ℝ} (irr : Irrational x) {m : ℕ} (p : 0 < m)
    (r : ℕ) : ∃ i j : ℕ, r ≤ i ∧ i ≤ r+m ∧ r ≤ j ∧ j ≤ r+m ∧ i ≠ j ∧
      ∃ z : ℤ, 0 < diff x i j z ∧ m*diff x i j z < 1 := by
  let f : Fin (m+1) → Fin m := fun i => bin x m p (r+i.val)
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have g : r+i.val ≠ r+j.val := fun h => ne (Fin.ext (by omega))
  have y := (distinct irr).ne g
  rcases lt_or_gt_of_ne y with l|l
  · exact ⟨r+j.val,r+i.val,by omega,by omega,by omega,by omega,g.symm,bin_gap eq.symm l⟩
  · exact ⟨r+i.val,r+j.val,by omega,by omega,by omega,by omega,g,bin_gap eq l⟩

end Collision251
#print axioms Collision251.distinct
#print axioms Collision251.bin_gap
#print axioms Collision251.close_pair
