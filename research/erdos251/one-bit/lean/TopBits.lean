import EarlierPositions

/-!
Direct integer formulation of the two-leading-bit and three-leading-bit
tests. The rate is a ratio of two finite cardinalities. The criterion
uses the observed band length and no asymptotic distribution premise.
-/

noncomputable section
namespace Boolean251
open Finset Remote251 Response251

def rate (M k d : ℕ) (S : Finset ℕ) : ℝ :=
  ((S.filter (fun y => (M:ℤ)*digit k d (y+1)<(2:ℤ)^k)).card:ℝ) / S.card

theorem rate_eq (M k d j : ℕ) (S : Finset ℕ) (fit : k ≤ 2^j) (loc : S ⊆ band j) :
    rate M k d S=fraction M k d S := by
  rw [rate,fraction,tally]
  congr 1
  rw [show (∑ y ∈ S, check M k d y) =
      ∑ y ∈ S, if (M:ℤ)*digit k d (y+1)<(2:ℤ)^k then (1:ℝ) else 0 from
        sum_congr rfl fun y hy => digit_check _ _ _ _ _ fit (loc hy),sum_boole]

def DirectSmall : Prop :=
  ∀ L : ℕ, ∃ j ≥ L,
    rate 4 (width j) (adjust j) (tested j 109) ≤
      rate 4 (width j) (adjust j) (band j)+3/50 ∨
    rate 8 (width j+1) (adjust j) (tested j 141) ≤
      rate 8 (width j+1) (adjust j) (band j)+1/40

theorem direct_pinned (hw : DirectSmall) : type_of% @Erdos251.erdos_251 := by
  apply leading_pinned
  intro L
  obtain ⟨j,hj,bad⟩ := hw (max 32 L)
  have f := width_ok j (by omega)
  have k : width j+1 ≤ 2^j := by unfold width at f ⊢;omega
  refine ⟨j,by omega,?_⟩
  rcases bad with bad|bad
  · have loc := (limited_sample j 109 (by omega) (by decide)).1.1
    rw [rate_eq _ _ _ j _ (by omega) loc,rate_eq _ _ _ j _ (by omega) Subset.rfl] at bad
    left
    rw [two]
    linarith only [bad]
  · have loc := (limited_sample j 141 (by omega) (by decide)).1.1
    rw [rate_eq _ _ _ j _ k loc,rate_eq _ _ _ j _ k Subset.rfl] at bad
    right
    rw [three]
    linarith only [bad]

#print axioms Boolean251.rate_eq
#print axioms Boolean251.direct_pinned
end Boolean251
