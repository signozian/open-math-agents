import Online

/-!
A one-bit test and its exact duration inside a gap. The arithmetic
of the positive part yields a factor of two when the gap contributions
are added. It accounts for the time before each new prime is observed.
-/

noncomputable section
namespace Boolean251
open Finset Remote251 Spectrum251

def bit (a D h : ℕ) : ℝ := if h ≤ D ∧ D < h+2*a then 1 else 0
def remaining (a x : ℕ) : ℝ := ((2*a-x:ℕ):ℝ)
def duration (a D g : ℕ) := ∑ i ∈ range g, bit a D (i+1)

theorem bit_range (a D h : ℕ) : 0 ≤ bit a D h ∧ bit a D h ≤ 1 := by
  unfold bit
  split_ifs <;> norm_num

theorem remaining_range (a x : ℕ) : 0 ≤ remaining a x ∧ remaining a x ≤ 2*a := by
  unfold remaining
  constructor
  · positivity
  · exact_mod_cast Nat.sub_le (2*a) x

theorem crossing (a D i : ℕ) :
    bit a D (i+1) = remaining a (D-(i+1)) - remaining a (D-i) := by
  rw [eq_sub_iff_add_eq]
  unfold bit remaining
  split_ifs
  · exact_mod_cast (show 1+(2*a-(D-i)) = 2*a-(D-(i+1)) by omega)
  · rw [zero_add]
    exact_mod_cast (show 2*a-(D-i) = 2*a-(D-(i+1)) by omega)

theorem duration_eq (a D g : ℕ) :
    duration a D g = remaining a (D-g) - remaining a D := by
  unfold duration
  simp_rw [crossing]
  rw [sum_range_sub (fun i => remaining a (D-i)),Nat.sub_zero]

theorem duration_le (a D g : ℕ) : duration a D g ≤ 2*a := by
  rw [duration_eq]
  exact (sub_le_self _ (remaining_range _ _).1).trans (remaining_range _ _).2

def openHeight (a e : ℕ) : ℝ := if G e < 2*(a:ℝ) then 1 else 0
def potential (a e : ℕ) := remaining a ⌊2*G e⌋₊

theorem height_range (a e : ℕ) : 0 ≤ openHeight a e ∧ openHeight a e ≤ 1 := by
  unfold openHeight
  split_ifs <;> norm_num

theorem potential_range (a e : ℕ) :
    0 ≤ potential a e ∧ potential a e ≤ 2*(a:ℝ) := remaining_range _ _

theorem floor_succ (e : ℕ) : ⌊2*G e⌋₊ = ⌊G (e+1)⌋₊ + g e := by
  rw [show 2*G e=G (e+1)+g e by linarith only [G_succ e],
    Nat.floor_add_natCast (G_pos (e+1)).le (g e)]

theorem final_bit (a e : ℕ) : bit a ⌊2*G e⌋₊ (g e) = openHeight a (e+1) := by
  have cmp : ⌊G (e+1)⌋₊ < 2*a ↔ G (e+1) < 2*(a:ℝ) := by
    rw [Nat.floor_lt (G_pos _).le]
    push_cast
    rfl
  unfold bit openHeight
  rw [floor_succ]
  by_cases h : G (e+1) < 2*(a:ℝ)
  · have := cmp.mpr h
    rw [if_pos h,if_pos (by omega)]
  · have := mt cmp.mp h
    rw [if_neg h,if_neg (by omega)]

theorem half_cost (a e : ℕ) :
    remaining a ⌊G e⌋₊ - potential a e ≤ (a:ℝ)*openHeight a e := by
  have bound : ⌊2*G e⌋₊ ≤ 2*⌊G e⌋₊+1 := by
    have lt : ⌊2*G e⌋₊ < 2*⌊G e⌋₊+2 := by
      rw [Nat.floor_lt (by linarith only [G_pos e])]
      push_cast
      linarith only [Nat.lt_floor_add_one (G e)]
    omega
  unfold openHeight
  split_ifs with small
  · rw [mul_one,sub_le_iff_le_add]
    unfold potential remaining
    exact_mod_cast (show 2*a-⌊G e⌋₊ ≤ a+(2*a-⌊2*G e⌋₊) by omega)
  · have le : 2*a ≤ ⌊G e⌋₊ := Nat.le_floor (by push_cast; exact not_lt.mp small)
    unfold remaining
    rw [Nat.sub_eq_zero_of_le le,Nat.cast_zero,mul_zero]
    linarith only [(potential_range a e).1]

theorem true_duration (a e : ℕ) :
    duration a ⌊2*G e⌋₊ (g e) ≤
      (a:ℝ)*openHeight a (e+1)+(potential a (e+1)-potential a e) := by
  rw [duration_eq,show ⌊2*G e⌋₊-g e=⌊G (e+1)⌋₊ by rw [floor_succ,Nat.add_sub_cancel]]
  change _ - potential a e ≤ _
  linarith only [half_cost a (e+1)]

#print axioms Boolean251.duration_eq
#print axioms Boolean251.final_bit
#print axioms Boolean251.half_cost
#print axioms Boolean251.true_duration
end Boolean251
