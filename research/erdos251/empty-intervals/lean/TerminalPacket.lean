import UnionOrders

/-!
Group the active masks using the least denominator, regardless of
how many numerators they have. The common terminal value ensures
that every propagated center belongs to the same short interval.
-/
noncomputable section
namespace Interval251
open Finset Remote251 Erase251 Zero251 Limit251 Average251
open Classical

def active (n L U : ℕ) (A : Finset ℕ) := ∃ m ∈ Icc L U, Hit n m A

def packet (n L U e k : ℕ) : Finset (Finset ℕ) :=
  (binSet n k).filter fun A => A.card=e ∧ active n L U A

variable {n L U m e k : ℕ} {A E : Finset ℕ}

theorem marker_radius (l : 0 < L) (u : U ≤ 2^n) (s : A ⊆ range n)
    (v : active n L U A) :
    2^A.card * (L:ℝ) * |node n A n-reference n| ≤ 1/8 := by
  obtain ⟨m,h,hv⟩ := v
  obtain ⟨p,q⟩ := mem_Icc.mp h
  have b := (mul_le_mul_of_nonneg_right
    (by exact_mod_cast p : (L:ℝ) ≤ m)
    (abs_nonneg _)).trans (sharp_error (l.trans_le p) (q.trans u) hv)
  have a := size_eq A n
  rw [inter_eq_right.mpr s] at a
  rw [reference,← same_suffix s,node_error]
  have w := mul_le_mul_of_nonneg_left b (by positivity : (0:ℝ) ≤ 2^n)
  rw [← mul_div_assoc,radial] at w
  rw [show (2:ℝ)^n = 2^kept A n * 2^A.card by rw [← pow_add,a]] at w
  linarith only [w]

theorem packet_shape (h : A ∈ packet n L U e k) :
    A ∈ binSet n k ∧ A.card=e ∧ active n L U A := mem_filter.mp h

theorem band_strict (a : A ∈ binSet n k) : 2^k < 2*first n A := by
  by_cases z : k=0
  · rw [z,pow_zero]
    have p := first_pos n A
    omega
  have b : ¬first n A ≤ 2^(k-1) := by
    intro h
    have v : rankBits n A ≤ k-1 := (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr h
    rw [(mem_filter.mp a).2] at v
    omega
  rw [show k=k-1+1 by omega,pow_succ,mul_comm]
  exact Nat.mul_lt_mul_of_pos_left (lt_of_not_ge b) (by decide)

theorem band_exponent (a : A ∈ binSet n k) (b : E ∈ binSet n k)
    (v : core n A = core n E) : twos n A ≤ twos n E := by
  by_contra! h
  have u := band_strict b
  rw [(core_spec n E).2,← v] at u
  have z := bin_ceiling n k A a
  rw [(core_spec n A).2] at z
  have w := Nat.mul_le_mul_right (core n A)
    (Nat.pow_le_pow_right (by decide : 0<2) (show twos n E+1 ≤ twos n A from h))
  rw [pow_succ',mul_assoc] at w
  exact u.not_ge (w.trans z)

theorem one_denominator (a : A ∈ binSet n k) (b : E ∈ binSet n k)
    (v : node n A n = node n E n) : first n A = first n E := by
  have z := same_core v
  have h := Nat.le_antisymm (band_exponent a b z) (band_exponent b a z.symm)
  rw [(core_spec n A).2,(core_spec n E).2,h,z]

end Interval251
#print axioms Interval251.marker_radius
#print axioms Interval251.band_strict
#print axioms Interval251.one_denominator
