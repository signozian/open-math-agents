import ArcAverage

/-!
An elementary translation argument gives both inequalities
for a closed target with no integral over the circle and with
no exceptional centers.
-/
noncomputable section
namespace Projective251
open Finset Remote251 Erase251 Zero251 Limit251 Average251 Interval251
open Classical

def Dense (x u : ℝ) (h : ℤ) :=
  ∀ t : ℝ, ∃ j z : ℤ, |j| ≤ h ∧ |(j:ℝ)*x-t-z| < u

variable {x u r : ℝ} {h K A B : ℤ}

theorem Dense.up (p : Dense x u h) (L M : ℤ) (y t r : ℝ) :
    (visits (Ico L (L+M)) x y r).card ≤
    (arcVisits (Ico (L-h) (L+M+h)) x (y-t) (r+u)).card := by
  obtain ⟨k,z,a,b⟩ := p t
  apply Finset.card_le_card_of_injOn (fun j : ℤ => j+k)
  · intro i v
    obtain ⟨l,e⟩ := mem_filter.mp v
    have w := mem_Ico.mp l
    have q := abs_le.mp a
    refine mem_filter.mpr ⟨mem_Ico.mpr (by dsimp only;omega),?_⟩
    rw [Int.cast_add,show ((i:ℝ)+k)*x+(y-t)=i*x+y+(k*x-t) by ring]
    exact arc_shift e b
  · intro i _ j _ v
    exact add_right_cancel v

theorem Dense.down (p : Dense x u h) (L M : ℤ) (y t r : ℝ) :
    (arcVisits (Ico (L+h) (L+M-h)) x (y-t) (r-u)).card ≤
    (visits (Ico L (L+M)) x y r).card := by
  obtain ⟨k,z,a,b⟩ := p t
  apply Finset.card_le_card_of_injOn (fun j : ℤ => j-k)
  · intro i v
    obtain ⟨l,e⟩ := mem_filter.mp v
    have w := mem_Ico.mp l
    have q := abs_le.mp a
    refine mem_filter.mpr ⟨mem_Ico.mpr (by dsimp only;omega),?_⟩
    rw [Int.cast_sub,show ((i:ℝ)-k)*x+y=i*x+(y-t)-(k*x-t) by ring]
    exact arc_back e b
  · intro i _ j _ v
    exact sub_left_inj.mp v

theorem int_length {i j : ℤ} (p : i ≤ j) : ((Ico i j).card:ℝ) = j-(i:ℝ) := by
  rw [Int.card_Ico,← Int.cast_sub]
  exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr p)

end Projective251
#print axioms Projective251.Dense.up
#print axioms Projective251.Dense.down
#print axioms Projective251.int_length
