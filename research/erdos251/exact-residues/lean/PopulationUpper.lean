import PopulationLower

/-!
A successful comparison leaves a common residue on the left and,
for each left mask, exactly one requested numerator on the right.
-/
noncomputable section
namespace Peak251
open Finset Remote251 Erase251 Filter
open Classical

def residueClass (e : ℕ) (K : ℤ) :=
  (powersetCard (2*e) (range (4*e))).filter fun A =>
    compatible e (closed A (4*e)) K

def integerClass (e : ℕ) (Q : ℤ) :=
  (powersetCard (3*e) (range (4*e))).filter fun B =>
    (closed B (4*e):ℤ) = Q

def Caps (e a b : ℕ) : Prop :=
  (∀ K : ℤ, (residueClass e K).card ≤ a) ∧
  (∀ Q : ℤ, (integerClass e Q).card ≤ b)

theorem common_code :
    ∀ᶠ e in atTop, ∀ K : ℤ, |scalar e K| ≤ 2^(6*e) →
      ∀ A B, (A,B) ∈ hits e → delta e A B = K := by
  filter_upwards [eventually_ge_atTop 6,close_of_signal] with e p f K k A B h
  obtain ⟨o,t⟩ := mem_hits.mp h
  rw [pair_code o] at t
  have u : 5*e+3 ≤ e^2 := by nlinarith
  have z := locked (f _ t) (f _ k) u u
  have v := mul_left_cancel₀ (by exact_mod_cast
    (factor_pos (by omega : 0 < e)).ne' : (factor e:ℝ) ≠ 0) z
  exact_mod_cast v

theorem population_upper :
    ∀ᶠ e in atTop, ∀ a b, Caps e a b → (hits e).card ≤ a*b := by
  filter_upwards [eventually_ge_atTop 2,common_code] with e p code a b bound
  by_cases h : (hits e).Nonempty
  · obtain ⟨K,_,t⟩ := witness_signal (by omega : 0 < e) (hits_pos.mp (card_pos.mpr h))
    have eq := code K t
    have incl : Set.MapsTo (fun z : Finset ℕ × Finset ℕ => z.1)
        (↑(hits e)) (↑(residueClass e K)) := by
      rintro ⟨A,B⟩ o
      have ha := (mem_hits.mp o).1
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨ha.left_bound,ha.left_count⟩,?_⟩
      rw [← eq A B o]
      exact ha.residue p
    have fibers (A : Finset ℕ) (_ : A ∈ residueClass e K) :
        ((hits e).filter fun z => z.1 = A).card ≤ b := by
      by_cases h₀ : ((hits e).filter fun z => z.1 = A).Nonempty
      · obtain ⟨⟨X,B⟩,hx⟩ := h₀
        obtain ⟨o,xa⟩ := mem_filter.mp hx
        change X = A at xa
        subst A
        have v := eq X B o
        refine le_trans (card_le_card_of_injOn Prod.snd ?_ ?_)
          (bound.2 (closed B (4*e)))
        · rintro ⟨Y,Z⟩ hy
          obtain ⟨w,l⟩ := mem_filter.mp hy
          change Y = X at l
          subst Y
          have s := (mem_hits.mp w).1
          have z := eq X Z w
          refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨s.right_bound,s.right_count⟩,?_⟩
          unfold delta at v z
          apply mul_left_cancel₀ (by positivity : (2:ℤ)^e ≠ 0)
          change (2:ℤ)^e * (closed Z (4*e):ℤ) = _
          linarith only [v,z]
        · intro y hy z hz h
          exact Prod.ext ((mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm) h
      · simp [not_nonempty_iff_eq_empty.mp h₀]
    rw [card_eq_sum_card_fiberwise incl]
    exact (sum_le_sum fibers).trans (by simpa using Nat.mul_le_mul_right b (bound.1 K))
  · simp [not_nonempty_iff_eq_empty.mp h]

end Peak251
#print axioms Peak251.common_code
#print axioms Peak251.population_upper
