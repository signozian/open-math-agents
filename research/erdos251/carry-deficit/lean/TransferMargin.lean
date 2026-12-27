import ChooseHalf
import RemoteVisits

/-!
The same small one-sided error controls an entire preceding
interval. All endpoints use the original sequence of gaps.
-/
noncomputable section
namespace Carry251
open Remote251

def accuracy : ℕ := 2^112

theorem positive_error (Q a i : ℕ) :
    0 ≤ a*G (i+1)-slope Q a i := by
  have v : 0 < (radix Q:ℝ) := by exact_mod_cast radix_pos Q
  apply sub_nonneg.mpr
  rw [slope,div_le_iff₀ v,mul_assoc,mul_comm (G _)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [radix,Nat.cast_pow,Nat.cast_ofNat,block_identity]
  exact le_add_of_nonneg_right (G_nonneg _)

theorem transfer_error {Q a b h i : ℕ}
    (s : Scale Q (8*accuracy*a*b)) (p : h ≤ Q) (u : i+1 ≤ 16*Q) :
    8*(accuracy:ℝ)*(((b*2^h:ℕ):ℝ)*(a*G (i+1)-slope Q a i)) ≤ 1 := by
  have z := s.close (t:=2^h) (by
    have m : 2^h ≤ (2:ℕ)^Q := Nat.pow_le_pow_right (by decide) p
    omega) u
  have t : 8*(accuracy:ℝ)*(((b*2^h:ℕ):ℝ)*(a*G (i+1)-slope Q a i)) =
      ((8*accuracy*a*b*2^h:ℕ):ℝ)*G (i+1) -
       (digits Q (8*accuracy*a*b*2^h) (i+1):ℝ)/radix Q := by
    unfold slope digits
    push_cast
    ring
  rw [t]
  linarith only [(abs_lt.mp z).1]

def translateInt (a b c i h : ℕ) : ℤ :=
  (a:ℤ)*(c+b*((word (i+1) h:ℤ)-p (i+1+h)))

theorem travel (Q a b c i h : ℕ) :
    (translateInt a b c i h:ℝ)-((b*2^h:ℕ):ℝ)*slope Q a i =
      a*((c:ℝ)-b*T (i+1+h))+
        ((b*2^h:ℕ):ℝ)*(a*G (i+1)-slope Q a i) := by
  have v := block_identity (i+1) h
  have z : G (i+1+h) = T (i+1+h)-p (i+1+h) := rfl
  rw [z] at v
  unfold translateInt
  push_cast
  linear_combination -(a:ℝ)*b*v

end Carry251
#print axioms Carry251.positive_error
#print axioms Carry251.transfer_error
#print axioms Carry251.travel
