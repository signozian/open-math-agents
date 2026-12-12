import Tuning

/-!
The remainder can be read using exactly k earlier prime positions,
without the additional prime used to form the earliest gap. The next
integer n is included as an ordinary integer, never as a prime mark.
-/

noncomputable section
namespace Boolean251
open Finset Remote251 Spectrum251 Response251

def earlierSum (e k : ℕ) := ∑ i ∈ range k, 2^i*p (e-i)

def digit (k d n : ℕ) : ℤ :=
  (-(d:ℤ)*((n:ℤ)+earlierSum (previous (n-1)) k)) % (2:ℤ)^k

theorem shift_positions (s k : ℕ) :
    earlierSum (s+(k+1)) (k+1) = 2*earlierSum (s+k) k+p (s+(k+1)) := by
  unfold earlierSum
  rw [sum_range_succ',Finset.mul_sum]
  simp only [pow_zero,Nat.sub_zero,one_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [show s+(k+1)-(i+1)=s+k-i by omega,pow_succ]
  ring

theorem collapse (s k : ℕ) :
    2*word s k+2^k*p s=p (s+k)+earlierSum (s+k) k := by
  induction k with
  | zero => simp [word,earlierSum]
  | succ k ih =>
    have step : p (s+k)+g (s+k) = p (s+(k+1)) :=
      Nat.add_sub_of_le (p_strictMono.monotone (by omega))
    rw [word,shift_positions,pow_succ]
    linarith only [step,ih]

theorem direct_digit (e k d h : ℕ) (hk : k ≤ e) (hp : 0 < h) (le : h ≤ g e) :
    digit k d (p e+h) = Boolean251.residue k d e h := by
  have rank : previous (p e+h-1)=e := by
    apply previous_eq e
    · omega
    · unfold g at le
      omega
  have f := collapse (e-k) k
  rw [Nat.sub_add_cancel hk] at f
  have eq : ((p e+h:ℕ):ℤ)+earlierSum e k =
      2*(word (e-k) k:ℤ)+h+2^k*(p (e-k):ℤ) := by
    exact_mod_cast (show p e+h+earlierSum e k=2*word (e-k) k+h+2^k*p (e-k) by omega)
  rw [digit,rank,eq,Boolean251.residue,signedWord]
  have z : -(d:ℤ)*(2*(word (e-k) k:ℤ)+h+2^k*(p (e-k):ℤ)) =
      -((d:ℤ)*(2*(word (e-k) k:ℤ)+h)) + (2:ℤ)^k*(-(d:ℤ)*p (e-k)) := by ring
  rw [z,Int.add_mul_emod_self_left]

theorem digit_check (M k d j y : ℕ) (fit : k ≤ 2^j) (pos : y ∈ band j) :
    check M k d y =
      if (M:ℤ)*digit k d (y+1) < (2:ℤ)^k then (1:ℝ) else 0 := by
  have count := Nat.monotone_primeCounting (mem_Ico.mp pos).1
  unfold p at count
  rw [Prior.pi_nth] at count
  let i := previous y
  have ok : 2^j ≤ i := by unfold i previous;omega
  have step : p i ≤ y := by
    have le : i < Nat.primeCounting y := by unfold i previous;omega
    by_contra! h
    have m := Nat.monotone_primeCounting' (show y+1 ≤ p i from h)
    change Nat.primeCounting y ≤ Nat.primeCounting' (Nat.nth Nat.Prime i) at m
    rw [Nat.primeCounting'_nth_eq] at m
    omega
  have hi : y < p (i+1) := by
    by_contra! h
    have m := Nat.monotone_primeCounting h
    unfold p at m
    rw [Prior.pi_nth] at m
    unfold i previous at m
    omega
  have eq : digit k d (y+1)=Boolean251.residue k d i (y-p i+1) := by
    rw [← direct_digit _ _ _ _ (fit.trans ok) (by omega) (by unfold g;omega)]
    rw [show p i+(y-p i+1)=y+1 by omega]
  rw [eq]
  rfl

#print axioms Boolean251.collapse
#print axioms Boolean251.direct_digit
#print axioms Boolean251.digit_check
end Boolean251
