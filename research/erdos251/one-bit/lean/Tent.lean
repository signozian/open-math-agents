import OneBit

/-!
Two sharper pointwise bounds. The duration inside a gap is represented
by a triangular function of the next height plus a telescoping term.
A linear lower bound works for a single threshold. Two thresholds
together give a larger absolute difference of proportions.
-/

noncomputable section
namespace Boolean251
open Finset Remote251 Spectrum251

def cut (a m : ℕ) := 2*a-m
def mark (a m : ℕ) : ℕ := if m < 2*a then 1 else 0
def slack (a e : ℕ) := remaining a ⌊G e⌋₊
def tent (a e : ℕ) := slack a e - potential a e

theorem mark_eq (a e : ℕ) :
    (mark a ⌊G e⌋₊:ℝ)=openHeight a e := by
  have cmp : ⌊G e⌋₊ < 2*a ↔ G e < 2*(a:ℝ) := by
    rw [Nat.floor_lt (G_pos _).le]
    push_cast
    rfl
  simp only [mark,cmp,openHeight]
  split_ifs <;> norm_num

theorem floors (e : ℕ) : ⌊2*G e⌋₊ ≤ 2*⌊G e⌋₊+1 := by
  have lt : ⌊2*G e⌋₊ < 2*⌊G e⌋₊+2 := by
    rw [Nat.floor_lt (by linarith only [G_pos e])]
    push_cast
    linarith only [Nat.lt_floor_add_one (G e)]
  omega

theorem one_nat (a m b : ℕ) (hb : b ≤ 2*m+1) :
    8*cut (7*a) m ≤ 56*a*mark (7*a) m+7*cut (7*a) b+7 := by
  unfold cut mark
  split_ifs <;> simp only [Nat.mul_one,Nat.mul_zero] <;> omega

theorem two_nat (a m b : ℕ) (hb : b ≤ 2*m+1) :
    3*cut (6*a) m+4*cut (9*a) m ≤
      24*a*(mark (6*a) m+mark (9*a) m)+3*(cut (6*a) b+cut (9*a) b)+6 := by
  unfold cut mark
  split_ifs <;> simp only [mul_add,Nat.mul_one,Nat.mul_zero] <;> omega

theorem one_point (a e : ℕ) :
    slack (7*a) e ≤ 7*(8*(a:ℝ)*openHeight (7*a) e - tent (7*a) e + 1) := by
  have h : 8*slack (7*a) e ≤ 56*(a:ℝ)*(mark (7*a) ⌊G e⌋₊:ℝ)+7*potential (7*a) e+7 := by
    unfold slack potential remaining
    exact_mod_cast one_nat a _ _ (floors e)
  rw [mark_eq] at h
  unfold tent
  linarith only [h]

theorem two_point (a e : ℕ) :
    slack (9*a) e ≤ 3*(8*(a:ℝ)*(openHeight (6*a) e+openHeight (9*a) e)
        - (tent (6*a) e+tent (9*a) e)+2) := by
  have h : 3*slack (6*a) e+4*slack (9*a) e ≤
      24*(a:ℝ)*((mark (6*a) ⌊G e⌋₊:ℝ)+(mark (9*a) ⌊G e⌋₊:ℝ))+
      3*(potential (6*a) e+potential (9*a) e)+6 := by
    unfold slack potential remaining
    exact_mod_cast two_nat a _ _ (floors e)
  rw [mark_eq,mark_eq] at h
  unfold tent
  linarith only [h]

theorem tent_identity (a e : ℕ) :
    duration a ⌊2*G e⌋₊ (g e) =
      tent a (e+1)+(potential a (e+1)-potential a e) := by
  rw [duration_eq,show ⌊2*G e⌋₊-g e=⌊G (e+1)⌋₊ by rw [floor_succ,Nat.add_sub_cancel]]
  change slack a (e+1) - potential a e = _
  unfold tent
  ring

theorem refined_day (a k d e : ℕ) (he : k ≤ e) (hd : 0 < d)
    (integral : ∃ z : ℤ, (d:ℝ)*G 0=z) :
    occupied a k d e ≤ tent a (e+1)+(potential a (e+1)-potential a e) +
        2*a*charge k d e := by
  rw [← tent_identity,occupied]
  rcases comparison k d e he hd integral with eq|cost
  · rw [eq]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (charge_nonnegative _ _ _))
  · have c := mul_le_mul_of_nonneg_left cost (show (0:ℝ) ≤ 2*a by positivity)
    have low : 0 ≤ duration a ⌊2*G e⌋₊ (g e) :=
      sum_nonneg fun _ _ => (bit_range _ _ _).1
    linarith only [low,c,duration_le a (deadline e k d) (g e)]

#print axioms Boolean251.one_point
#print axioms Boolean251.two_point
#print axioms Boolean251.tent_identity
#print axioms Boolean251.refined_day
end Boolean251
