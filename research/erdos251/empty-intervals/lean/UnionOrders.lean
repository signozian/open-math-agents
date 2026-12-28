import TerminalTrace

/-!
All large omission counts together cost a single terminal interval.
A multiplier is counted just once, regardless of the number of masks.
-/
noncomputable section
namespace Interval251
open Finset Remote251 Erase251 Zero251 Limit251 Average251
open Classical

def support (n L U : ℕ) (F : Finset (Finset ℕ)) :=
  (Icc L U).filter (fun m => ∃ A ∈ F, Hit n m A)

def allHits (n L U : ℕ) := support n L U (range n).powerset

variable {n L U m t z j : ℕ} {F G : Finset (Finset ℕ)}

theorem support_iff : m ∈ support n L U F ↔
    L ≤ m ∧ m ≤ U ∧ ∃ A ∈ F, Hit n m A := by
  simp only [support,mem_filter,mem_Icc,and_assoc]

theorem same_low (p : 0 < n) (l : m < 2^n) (u : t < 2^n) {a b : ℤ}
    (e : (m:ℤ)*bits n-2^n*a = (t:ℤ)*bits n-2^n*b) : m=t := by
  have w : ((m*bits n:ℕ):ℤ) ≡ ((t*bits n:ℕ):ℤ) [ZMOD (2:ℤ)^n] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨b-a,?_⟩
    push_cast
    linarith only [e]
  have z : m*bits n ≡ t*bits n [MOD 2^n] := by
    change ((m*bits n) % 2^n) = ((t*bits n) % 2^n)
    apply Int.ofNat_inj.mp
    rw [Int.natCast_mod,Int.natCast_mod,Nat.cast_pow,Nat.cast_ofNat]
    exact w
  exact (Nat.ModEq.cancel_right_of_coprime
    ((Nat.coprime_two_left.mpr (bits_odd p)).pow_left n) z).eq_of_lt_of_lt l u

theorem high_orders (p : 0 < n) (u : U < 2^n) (s : onList n F)
    (a : ∀ A ∈ F, j ≤ A.card) :
    (support n L U F).card ≤ 3*2^(n-j) := by
  have get (m : ℕ) (hm : m ∈ support n L U F) :
      ∃ z : ℤ, |(m:ℤ)*bits n-2^n*z| ≤ (2:ℤ)^(n-j) := by
    obtain ⟨_,_,A,ha,h⟩ := support_iff.mp hm
    exact terminal_integer (s A ha) h (a A ha)
  choose! w hw using get
  let f := fun m : ℕ => (m:ℤ)*bits n-2^n*w m
  let q := (2:ℤ)^(n-j)
  have sub : Set.MapsTo f ↑(support n L U F) ↑(Icc (-q) q) :=
    fun m hm => mem_Icc.mpr (abs_le.mp (hw m hm))
  have inj : Set.InjOn f ↑(support n L U F) := by
    intro r hr t ht eq
    exact same_low p ((support_iff.mp hr).2.1.trans_lt u)
      ((support_iff.mp ht).2.1.trans_lt u) eq
  apply (card_le_card_of_injOn f sub inj).trans
  rw [Int.card_Icc]
  have h : (1:ℤ) ≤ q := one_le_pow₀ (by norm_num)
  have q' : q = ((2^(n-j):ℕ):ℤ) := by simp [q]
  omega

end Interval251
#print axioms Interval251.support_iff
#print axioms Interval251.same_low
#print axioms Interval251.high_orders
