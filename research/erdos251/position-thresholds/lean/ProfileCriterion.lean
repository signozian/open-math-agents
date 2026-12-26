import PriceComparison

/-!
Conditional interface to exactly the upstream real-valued statement.
The empirical separation property below is open.
-/
noncomputable section
namespace Bridge251
open Remote251 Phase251

def Separates : Prop :=
  ∀ d : ℕ, 0 < d → ∃ s : Sample d, s.price < s.value

theorem separates_grid (h : Separates) (d : ℕ) (hd : 0 < d) : ¬ Grid d := by
  obtain ⟨s,good⟩ := h d hd
  exact fun ok => good.not_ge (s.compare ok)

theorem positions_pinned (h : Separates) : type_of% @Erdos251.erdos_251 := by
  have nonrat : Irrational classicalTotal := by
    by_contra rat
    obtain ⟨x,hx⟩ := exists_rat_of_not_irrational rat
    apply separates_grid h x.den x.den_pos
    apply grid_of_integral x.den x.num
    rw [hx,Rat.cast_def]
    field_simp [show (x.den:ℝ)≠0 by exact_mod_cast x.den_nz]
  change Irrational total
  rw [classicalTotal_eq] at nonrat
  exact Irrational.of_div_ratCast (q := (2:ℚ)) (by exact_mod_cast nonrat)

end Bridge251
#print axioms Bridge251.separates_grid
#print axioms Bridge251.positions_pinned
