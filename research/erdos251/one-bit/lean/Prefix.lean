import ArcBound

/-!
The observation uses one integer remainder. With M=4 it tests whether
the first two of the k bits are both zero. Its score is assigned before
checking the primality of the integer being tested.
-/

noncomputable section
namespace Boolean251
open Finset Remote251 Response251 Spectrum251

def signedWord (k d e h : ℕ) : ℤ :=
  -((d:ℤ)*(2*(word (e-k) k:ℤ)+h))

def residue (k d e h : ℕ) : ℤ := signedWord k d e h % (2:ℤ)^k

def flag (M k d e h : ℕ) : ℝ :=
  if (M:ℤ)*Boolean251.residue k d e h < (2:ℤ)^k then 1 else 0

def check (M k d y : ℕ) :=
  flag M k d (previous y) (y-p (previous y)+1)

def tally (M k d : ℕ) (S : Finset ℕ) :=
  ∑ y ∈ S, check M k d y

def fraction (M k d : ℕ) (S : Finset ℕ) := tally M k d S / S.card

theorem flag_lower (M k d e h : ℕ) : 0 ≤ flag M k d e h := by
  unfold flag
  split_ifs <;> norm_num

theorem height_int (d i : ℕ) (start : ∃ z : ℤ, (d:ℝ)*G 0=z) :
    ∃ z : ℤ, (d:ℝ)*G i=z := by
  obtain ⟨z,hz⟩ := start
  induction i with
  | zero => exact ⟨z,hz⟩
  | succ i ih =>
    obtain ⟨v,hv⟩ := ih
    refine ⟨2*v-(d:ℤ)*g i,?_⟩
    rw [G_succ]
    push_cast
    linear_combination 2*hv

namespace Profile
variable (b : Profile)

/-- The modulus and the number of arcs fix the physical period. -/
structure Match (M k d : ℕ) : Prop where
  size : (M:ℝ)*b.H=b.P
  period : b.P*d=(2:ℝ)^k

theorem phase (k d e h : ℕ) (he : k ≤ e) (per : b.P*d=(2:ℝ)^k)
    (integral : ∃ z : ℤ, (d:ℝ)*G 0=z) :
    Int.fract ((2*G e-h)/b.P) = (Boolean251.residue k d e h:ℝ)/(2:ℝ)^k := by
  obtain ⟨z,hz⟩ := height_int d (e-k) integral
  have hist := block_identity (e-k) k
  rw [Nat.sub_add_cancel he] at hist
  have eq : (2*G e-h)/b.P = (signedWord k d e h:ℝ)/((2^k:ℕ):ℝ)+((2*z:ℤ):ℝ) := by
    have pp := b.ppos
    unfold signedWord
    push_cast
    have hp : (2:ℝ)^k ≠ 0 := by positivity
    have reduce : (2*G e-h)/b.P * 2^k = (2*G e-h)*d := by
      rw [← per,← mul_assoc,div_mul_cancel₀ _ pp.ne']
    apply (mul_left_inj' hp).mp
    rw [reduce,add_mul,div_mul_cancel₀ _ hp,← hz]
    linear_combination -2*(d:ℝ)*hist
  rw [eq,Int.fract_add_intCast,Int.fract_div_intCast_eq_div_intCast_mod,Boolean251.residue]
  push_cast
  rfl

theorem flag_eq (M k d e h : ℕ) (he : k ≤ e) (cfg : b.Match M k d)
    (integral : ∃ z : ℤ, (d:ℝ)*G 0=z) :
    flag M k d e h=b.mark (2*G e-h) := by
  have cmp : b.residue (2*G e-h) < b.H ↔ (M:ℤ)*Boolean251.residue k d e h < (2:ℤ)^k := by
    rw [Profile.residue,b.phase k d e h he cfg.period integral,← cfg.size]
    have m : (0:ℝ) < b.H := b.hpos
    rw [show (M:ℝ)*b.H*(((Boolean251.residue k d e h:ℤ):ℝ)/2^k) =
         b.H*(((M:ℝ)*Boolean251.residue k d e h)/2^k) by ring]
    rw [mul_lt_iff_lt_one_right m, div_lt_one (by positivity)]
    norm_cast
  unfold flag mark
  split_ifs <;> first | rfl | tauto

end Profile
#print axioms Boolean251.height_int
#print axioms Boolean251.Profile.phase
#print axioms Boolean251.Profile.flag_eq
end Boolean251
