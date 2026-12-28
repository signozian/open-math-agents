import TruePrefix

/-!
A certificate alternates increases of a lower bound, ordinary
returns and skipped ranks. Each numerical check uses the exact
prime numerator and the same guard at both endpoints.
-/
noncomputable section
namespace Parity251
open Finset
open Classical

open Principal251

def modulus (n : ℕ) := 2^(82024-n)

def lowerOK (n h b d : ℕ) : Prop :=
  let m := modulus n
  let a := b*literal / m
  let c := d*literal / m + 1
  n < 65536 ∧ 0 < h ∧ 0 < b ∧ 0 < d ∧ h < b+d ∧
  b*c = a*d+1 ∧
  2*h*(a*m) + m < 2*h*(b*literal) ∧
  2*h*(d*(literal+2^38)) + m < 2*h*(c*m)

def upperOK (n h q : ℕ) : Prop :=
  let m := modulus n
  let t := q*literal % m
  n < 65536 ∧ 0 < h ∧ 0 < q ∧ q ≤ h ∧ t+q*2^38 < m ∧
  1000000*h*min (t+q*2^38) (m-t) < 499994*m

instance lowerDec (n h b d : ℕ) : Decidable (lowerOK n h b d) := by
  unfold lowerOK
  infer_instance

instance upperDec (n h q : ℕ) : Decidable (upperOK n h q) := by
  unfold upperOK
  infer_instance

def verify (strict : Bool) (m l : ℕ) : ℕ → ℕ → List (ℕ × ℕ) → Bool
  | n,h,[] => decide (n=m ∧ h=l)
  | n,h,(b,d)::r =>
    if d=0 then
      if b=0 then !strict && verify strict m l (n+1) h r
      else decide (upperOK n h b) && verify strict m l (n+1) h r
    else decide (lowerOK n h b d) && verify strict m l n (b+d) r

theorem singleton (strict : Bool) (m l n h b d : ℕ) :
    verify strict m l n h [(b,d)] = true → d ≠ 0 → lowerOK n h b d := by
  intro f z
  rw [verify,if_neg z,Bool.and_eq_true,decide_eq_true_eq] at f
  exact f.1

end Parity251
#print axioms Parity251.singleton
