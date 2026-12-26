import CommonShift

/-!
At some one of five consecutive input lengths there are no hits at
all whenever the original dyadic orbit strays from the integer grid
on this group of five digits. The denominator tested grows with k.
-/
noncomputable section
namespace Limit251
open Finset Remote251 Erase251 Zero251 Filter
open Classical

variable {d n k j : ℕ}

def Sized (d k j : ℕ) :=
  0 < k ∧ j < 5 ∧ 16*d*cap (4*k+j) ≤ 2^k

theorem Sized.height (h : Sized d k j) (hd : 0 < d) :
    1/4 ≤ base (refSum (4*k+j)) (4*k+j) := by
  apply sample_height
  apply le_trans (Nat.mul_le_mul_right _ (by omega : 4 ≤ 16*d))
  exact h.2.2.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem Sized.depth (h : Sized d k j) : 16*(d*2^k)*cap (4*k+j) ≤ 2^(4*k+j) := by
  have a := Nat.mul_le_mul_right (2^k) h.2.2
  rw [← pow_add] at a
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k+k ≤ 4*k+j))
  apply le_trans _ a
  exact le_of_eq (by ring)

theorem Sized.empty (h : Sized d k j)
    (far : ∀ z : ℤ, 1/4 ≤ |2^(5*k+j)*((d:ℝ)*classicalTotal)-z|) :
    lattice (4*k+j) (d*2^k) 0 = ∅ := by
  apply eq_empty_of_forall_notMem
  intro A ha
  obtain ⟨u,a,e⟩ := mem_filter.mp ha
  rw [add_zero] at e
  obtain ⟨b,f⟩ := original_near (mem_powerset.mp u) h.depth ⟨a,e⟩
  have eq : 2^(4*k+j)*(((d*2^k:ℕ):ℝ)*classicalTotal) =
      2^(5*k+j)*((d:ℝ)*classicalTotal) := by
    push_cast
    rw [show 5*k+j=4*k+j+k by omega,pow_add]
    ring
  rw [eq] at f
  exact f.not_ge (far b)

theorem empty_five (hx : Irrational classicalTotal) (hd : 0 < d) (K : ℕ) :
    ∃ k ≥ K, ∃ j : ℕ, Sized d k j ∧ lattice (4*k+j) (d*2^k) 0 = ∅ := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventual_five hd)
  obtain ⟨k,b,j,l,f⟩ := five _ (hx.natCast_mul hd.ne') (max K N)
  obtain ⟨p,u⟩ := hN k (le_trans (le_max_right _ _) b)
  have s : Sized d k j := ⟨p,l,u j l⟩
  exact ⟨k,(le_max_left _ _).trans b,j,s,s.empty f⟩

end Limit251
#print axioms Limit251.Sized.height
#print axioms Limit251.Sized.empty
#print axioms Limit251.empty_five
