import CarryMatch

/-!
Move back from one visit along the orbit. On every rank in the
resulting interval, at least one sixteenth of the multipliers make
the next observed symbol odd.
-/
noncomputable section
namespace Carry251
open Remote251 Finset
open Classical

def menu (Q : ℕ) := Icc 1 (4*2^Q : ℕ)
def row (Q r : ℕ) := Ico r (r+Q)
def missing (Q a i : ℕ) :=
  (menu Q).filter fun t => Odd (symbol Q (a*t) (i+1))

structure Window (Q r : ℕ) : Prop where
  end_le : r+Q ≤ 16*Q

def Active (Q a r : ℕ) := ∀ i ∈ row Q r, (menu Q).card ≤ 16*(missing Q a i).card

variable {Q a r i : ℕ}

theorem menu_size (Q : ℕ) : (menu Q).card=4*2^Q := by
  rw [menu,Nat.card_Icc]
  omega

theorem row_size (Q r : ℕ) : (row Q r).card=Q := by
  rw [row,Nat.card_Ico]
  omega

theorem Window.right (w : Window Q r) (m : i ∈ row Q r) : i+1 ≤ 16*Q := by
  have g := (mem_Ico.mp m).2
  exact g.trans_le w.end_le

theorem previous {x : ℝ} {i n : ℕ} (l : i ≤ n) (r : Away ((2:ℝ)^n*x)) :
    Away (((2^(n-i):ℕ):ℝ)*((2:ℝ)^i*x)) := by
  push_cast
  rw [← mul_assoc,← pow_add,Nat.sub_add_cancel l]
  exact r

theorem Scale.active (h : Scale Q a) (v : Visit classicalTotal Q a) :
    ∃ r : ℕ, Window Q r ∧ Active Q a r := by
  obtain ⟨n,l,u,d⟩ := v
  have w : Window Q (n-Q) := ⟨by omega⟩
  refine ⟨n-Q,w,?_⟩
  intro i hrow
  have t := mem_Ico.mp hrow
  have b : i+1 ≤ n := by omega
  have m : 2^(n-(i+1)) ≤ (2:ℕ)^Q :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have x := previous (x:=(a:ℝ)*classicalTotal) b d
  have g : 2^Q ≤ 4*(missing Q a i).card := by
    apply many_multipliers m x
    intro k s g y
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨s,g⟩,h.odd g (w.right hrow) y⟩
  rw [menu_size]
  omega

end Carry251
#print axioms Carry251.menu_size
#print axioms Carry251.row_size
#print axioms Carry251.Window.right
#print axioms Carry251.previous
#print axioms Carry251.Scale.active
