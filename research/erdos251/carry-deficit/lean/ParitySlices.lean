import FloorTransfer

/-!
Equality at the lower boundary of the middle half is counted.
Equality at the upper boundary is excluded by the rounding rule.
-/
noncomputable section
namespace Carry251
open Remote251 Finset
open Classical

theorem read_sides (u v : ℕ) (l : 0 < v) :
    (read u v:ℝ) ≤ 2*((u:ℝ)/v)+1/2 ∧
    2*((u:ℝ)/v)+1/2 < (read u v:ℝ)+1 := by
  have a : 2*v*read u v ≤ 4*u+v := Nat.mul_div_le _ _
  have b : 4*u+v < 2*v*(read u v+1) := Nat.lt_mul_div_succ _ (by positivity)
  have x : 2*(v:ℝ)*read u v ≤ 4*u+v := by exact_mod_cast a
  have y : 4*(u:ℝ)+v < 2*v*((read u v:ℝ)+1) := by exact_mod_cast b
  have p : 0 < (v:ℝ) := by exact_mod_cast l
  constructor
  · apply le_of_mul_le_mul_right _ p
    rw [add_mul,mul_assoc,div_mul_cancel₀ _ p.ne']
    linarith only [x]
  · apply lt_of_mul_lt_mul_right _ p.le
    rw [add_mul,mul_assoc,div_mul_cancel₀ _ p.ne']
    linarith only [y]

theorem odd_cut (u v : ℕ) (l : 0 < v) :
    (if Odd (read u v) then (1:ℝ) else 0) = cut (1/4) ((u:ℝ)/v) := by
  let m := read u v / 2
  have w := read_sides u v l
  have first : ⌊(u:ℝ)/v+1/4⌋=(m:ℤ) := by
    have b : (2:ℝ)*m ≤ read u v := by
      exact_mod_cast (show 2*m ≤ read u v by unfold m; omega)
    have c : (read u v:ℝ) ≤ 2*m+1 := by
      exact_mod_cast (show read u v ≤ 2*m+1 by unfold m; omega)
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith only [b,c,w.1,w.2]
  unfold cut
  rw [first]
  split_ifs with h
  · rw [Nat.odd_iff] at h
    have b : (read u v:ℝ) = 2*m+1 := by
      exact_mod_cast (show read u v=2*m+1 by unfold m; omega)
    have second : ⌊(u:ℝ)/v+1/4+1/2⌋=(m:ℤ)+1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith only [b,w.1,w.2]
    rw [second]
    push_cast
    ring
  · rw [Nat.odd_iff] at h
    have b : (read u v:ℝ) = 2*m := by
      exact_mod_cast (show read u v=2*m by unfold m; omega)
    have second : ⌊(u:ℝ)/v+1/4+1/2⌋=(m:ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith only [b,w.1,w.2]
    rw [second,sub_self]

def slope (Q a i : ℕ) : ℝ := (a:ℝ)*word (i+1) (size Q)/radix Q

theorem count_cut (Q a i : ℕ) : ((missing Q a i).card:ℝ) =
    ∑ t ∈ menu Q, cut (1/4) (t*slope Q a i) := by
  rw [missing,card_filter]
  push_cast
  refine sum_congr rfl (fun t _ => ?_)
  unfold symbol
  rw [odd_cut _ _ (radix_pos Q)]
  congr 1
  unfold digits slope
  push_cast
  ring

end Carry251
#print axioms Carry251.read_sides
#print axioms Carry251.odd_cut
#print axioms Carry251.count_cut
