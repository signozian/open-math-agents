import HalfDigits

/-!
The two zero-phase arguments produce a difference of energies at
least the partial quotient less two. This lower bound adds over digits.
-/
noncomputable section
namespace Principal251
open Finset
open Classical

variable {a b u v : ℝ} {j h l : ℕ}

theorem two_energies (p : UnitStep a) (s : u ≤ 0) (c : v ≤ 1/2)
    (d : 1-2*a ≤ 2*v) : 1/a-2 ≤ energy a u - energy a v := by
  have y : (1-a)^2 ≤ (2*u+a-1)^2 := by
    rw [sq_le_sq,abs_of_nonneg (sub_nonneg.mpr p.2.le)]
    exact le_trans (by linarith only [s]) (neg_le_abs _)
  have z : (2*v+a-1)^2 ≤ a^2 := by
    rw [sq_le_sq,abs_of_pos p.1,abs_le]
    constructor <;> linarith only [c,d]
  unfold energy
  rw [← sub_div,le_div_iff₀ p.1,sub_mul,div_mul_cancel₀ _ p.1.ne']
  linarith only [y,z]

theorem increase_gap (p : UnitStep a) (q : UnitStep b) (e : 1/a=j+b)
    (f : PairFits b h l) :
    ∃ H L : ℕ, PairFits a H L ∧ turn a 0 H = l ∧ turn a 0 L = h ∧
      H+L=j*(h+l)+(turn b 0 h+turn b 0 l)+j/2 ∧
      pulse b 0 h - pulse b 0 l + j - 2 ≤ pulse a 0 H - pulse a 0 L := by
  let H := restore j b l 0
  let L := restore j b h (j/2)
  obtain ⟨rh,ah,bh⟩ := restore_high p q e f
  obtain ⟨rl,al,bl,d⟩ := restore_low p q e f
  refine ⟨H,L,⟨ah,bh,al,bl⟩,rh,rl,?_,?_⟩
  · unfold H L restore
    ring
  have c : 1/a-2 ≤ energy a (residue a H)-energy a (residue a L) :=
    two_energies p bh bl d
  change turn a 0 H = l at rh
  change turn a 0 L = h at rl
  rw [shifted_reciprocity p e 0 H,shifted_reciprocity p e 0 L,rh,rl,(start_values p).2]
  unfold residue at c
  linarith only [c,q.1,e]

end Principal251
#print axioms Principal251.two_energies
#print axioms Principal251.increase_gap
