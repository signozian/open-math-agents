import TwoBits

/-!
A short arc in a periodic countdown. A bounded primitive controls its
time integral. Increasing the arc by one unit in the primitive handles
all sampling errors at integer locations.
-/

noncomputable section
namespace Boolean251
open Finset Remote251 Spectrum251

structure Profile where
  H : ℝ
  P : ℝ
  r : ℝ
  tall : 10000 ≤ H
  sep : 4*H ≤ P
  pos : 0 ≤ r
  small : r ≤ 1
  balance : r*(P-H)=2*H

namespace Profile
variable (b : Profile)

def c := (b.H+1)/b.P
def q := (1+b.r)/2
def residue (x : ℝ) := b.P * Int.fract (x/b.P)
def mark (x : ℝ) : ℝ := if b.residue x < b.H then 1 else 0
def primitive (x : ℝ) := min (b.residue x) (b.H+1) - b.c*b.residue x

theorem hpos : 0 < b.H := by linarith only [b.tall]
theorem ppos : 0 < b.P := by linarith only [b.hpos,b.sep]
theorem cpos : 0 ≤ b.c := div_nonneg (by linarith only [b.hpos]) b.ppos.le
theorem ch : b.c*b.P=b.H+1 := div_mul_cancel₀ _ b.ppos.ne'
theorem cle : b.c ≤ b.r := by
  apply (mul_le_mul_iff_left₀ b.ppos).mp
  rw [b.ch]
  linarith only [b.balance,mul_nonneg b.pos b.hpos.le,b.tall]
theorem qpos : 0 ≤ b.q := by unfold q;linarith only [b.pos]
theorem rates : 0 ≤ b.r-b.c ∧ b.r-b.c ≤ 1 := by
  constructor <;> linarith only [b.cle,b.cpos,b.small]

theorem residue_range (x : ℝ) : 0 ≤ b.residue x ∧ b.residue x < b.P := by
  unfold residue
  refine ⟨mul_nonneg b.ppos.le (Int.fract_nonneg _),?_⟩
  simpa only [mul_one] using mul_lt_mul_of_pos_left (Int.fract_lt_one (x/b.P)) b.ppos

theorem exact_residue (x : ℝ) (lo : 0 ≤ x) (hi : x < b.P) : b.residue x=x := by
  rw [residue,Int.fract_eq_self.mpr ⟨div_nonneg lo b.ppos.le,(div_lt_one b.ppos).mpr hi⟩,
    mul_div_cancel₀ _ b.ppos.ne']

theorem translated (x y : ℝ) (k : ℤ) (eq : x=y+k*b.P) :
    b.residue x=b.residue y := by
  rw [residue,residue,eq,add_div,mul_div_cancel_right₀ _ b.ppos.ne',Int.fract_add_intCast]

theorem step (x : ℝ) (small : b.residue x+1 < b.P) :
    b.residue (x+1) = b.residue x+1 := by
  have eq : x+1=b.residue x+1+((⌊x/b.P⌋:ℤ):ℝ)*b.P := by
    have r := congrArg (fun y : ℝ => b.P*y) (Int.fract_add_floor (x/b.P))
    change b.P*(_+_)=b.P*(x/b.P) at r
    rw [mul_div_cancel₀ _ b.ppos.ne'] at r
    unfold residue
    linarith only [r]
  rw [b.translated _ _ _ eq,b.exact_residue _ (by linarith only [(b.residue_range x).1]) small]

theorem primitive_range (x : ℝ) : 0 ≤ b.primitive x ∧ b.primitive x ≤ b.H+1 := by
  obtain ⟨lo,hi⟩ := b.residue_range x
  have a := mul_le_mul_of_nonneg_right (b.cle.trans b.small) lo
  have v := mul_le_mul_of_nonneg_left hi.le b.cpos
  rw [b.ch] at v
  unfold primitive
  exact ⟨sub_nonneg.mpr (le_min (by linarith only [a]) v),
    (sub_le_self _ (mul_nonneg b.cpos lo)).trans (min_le_right _ _)⟩

theorem daily (x : ℝ) : b.mark x ≤ b.c+(b.primitive (x+1)-b.primitive x) := by
  by_cases near : b.residue x+1 < b.P
  · rw [mark,primitive,primitive,b.step x near]
    split_ifs with h
    · rw [min_eq_left (by linarith only [h] : b.residue x+1 ≤ b.H+1),
        min_eq_left (by linarith only [h] : b.residue x ≤ b.H+1)]
      linarith
    · have h0 := min_le_min_right (b.H+1) (show b.residue x ≤ b.residue x+1 by linarith)
      linarith only [h0]
  · have far : b.H+1 ≤ b.residue x := by linarith only [near,b.sep,b.tall]
    have a := mul_le_mul_of_nonneg_left (le_of_not_gt near) b.cpos
    rw [b.ch] at a
    have low := (b.primitive_range (x+1)).1
    rw [mark,if_neg (by linarith only [far] : ¬ b.residue x < b.H)]
    have high : b.primitive x ≤ b.c := by
      rw [primitive,min_eq_right far]
      linarith only [a]
    linarith only [high,low]

theorem span (x : ℝ) (g : ℕ) :
    (∑ i ∈ range g, b.mark (x+i)) ≤ b.c*g + (b.primitive (x+g)-b.primitive x) := by
  have cmp (i : ℕ) : b.mark (x+i) ≤ b.c+
      (b.primitive (x+((i+1:ℕ):ℝ))-b.primitive (x+i)) := by
    push_cast
    rw [← add_assoc]
    exact b.daily (x+i)
  have s := sum_le_sum (s:=range g) (fun i _ => cmp i)
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,
    sum_range_sub (fun i => b.primitive (x+i)),Nat.cast_zero,add_zero,mul_comm (g:ℝ)] at s
  exact s

#print axioms Boolean251.Profile.daily
#print axioms Boolean251.Profile.span
end Profile
end Boolean251
