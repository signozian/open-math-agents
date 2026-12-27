import PrimeFactors

/-!
Integer rounding with a uniform error margin. The word test
observes the parity of the nearest integer to twice a quotient.
The tie convention always rounds toward the larger integer.
-/
noncomputable section
namespace Carry251

def read (u v : ℕ) : ℕ := (4*u+v)/(2*v)

theorem read_margin (u v : ℕ) (l : 0 < v) :
    |2*((u:ℝ)/v)-(read u v:ℝ)| ≤ 1/2 := by
  have a : 2*v*read u v ≤ 4*u+v := Nat.mul_div_le _ _
  have b : 4*u+v < 2*v*(read u v+1) := Nat.lt_mul_div_succ _ (by positivity)
  have x : 2*(v:ℝ)*read u v ≤ 4*u+v := by exact_mod_cast a
  have y : 4*(u:ℝ)+v < 2*v*((read u v:ℝ)+1) := by exact_mod_cast b
  have p : 0 < (v:ℝ) := by exact_mod_cast l
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_right _ p <;>
    rw [sub_mul,mul_assoc 2,div_mul_cancel₀ _ p.ne'] <;> linarith only [x,y]

theorem read_odd {u v : ℕ} (l : 0 < v) {t : ℝ}
    (a : |(u:ℝ)/v-t| < 1/12)
    (b : ∀ k : ℤ, 1/3 ≤ |t-k|) : Odd (read u v) := by
  by_contra g
  have e := Nat.mod_add_div (read u v) 2
  rw [Nat.odd_iff] at g
  let m := read u v / 2
  have q : read u v=2*m := by unfold m; omega
  have r : (read u v:ℝ)=2*m := by exact_mod_cast q
  have s := read_margin u v l
  rw [r] at s
  have c := b (m:ℤ)
  push_cast at c
  apply c.not_gt
  rw [abs_lt]
  constructor <;> linarith only [abs_lt.mp a,abs_le.mp s]

theorem read_even {u v : ℕ} (l : 0 < v) (k : ℤ)
    (a : |(u:ℝ)/v-k| < 1/12) : ¬ Odd (read u v) := by
  have w := read_margin u v l
  have g : |(((read u v:ℤ)-2*k:ℤ):ℝ)| < 1 := by
    push_cast
    rw [abs_lt]
    constructor <;> linarith only [abs_lt.mp a,abs_le.mp w]
  have t := Info251.cast_zero g
  rw [Nat.odd_iff]
  omega

end Carry251
#print axioms Carry251.read_margin
#print axioms Carry251.read_odd
#print axioms Carry251.read_even
