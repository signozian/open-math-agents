import RemoteVisits

/-!
A uniform interval of rank scales, with a fixed relative deficit
at zero for each multiplier in the stated finite range.
-/
noncomputable section
namespace Carry251
open Remote251 Collision251

variable {Q : ℕ}

set_option exponentiation.threshold 4096 in
theorem certified_gain (l : 3000000000000000 ≤ Q) (u : Q ≤ 16000000000000000) :
    ∀ a : ℕ, 0 < a → a ≤ 2^1120 →
      ∃ r : ℕ, Window Q r ∧ Active Q a r ∧
         16*observed Q a r ≤ 15*baseline Q r := by
  obtain ⟨i,s,h⟩ := whole_range
  intro a p b
  obtain ⟨t,k,x⟩ := h a p b
  have v := s.rank
  have g : Scale Q a := ⟨by omega,p,
    b.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩
  have e : Visit classicalTotal Q a := ⟨i+t,by omega,by omega,x⟩
  obtain ⟨r,w,y⟩ := g.active e
  exact ⟨r,w,y,g.gain w y⟩

set_option exponentiation.threshold 4096 in
theorem certified_drop (l : 3000000000000000 ≤ Q) (u : Q ≤ 16000000000000000) :
    Drop Q := by
  have s := basic_scale (by omega : 32 ≤ Q)
  have t : Q ≤ 2^1120 := u.trans ((show 16000000000000000 ≤ 2^60 by decide).trans
    (Nat.pow_le_pow_right (by decide) (by decide)))
  obtain ⟨r,w,_,b⟩ := certified_gain l u (factor Q) s.positive
    ((factor_bounds (by omega : 0 < Q)).2.trans t)
  have p := base_positive (by omega : 0 < Q) r
  exact ⟨_,r,s,dvd_refl _,w,by omega⟩

end Carry251
#print axioms Carry251.certified_gain
#print axioms Carry251.certified_drop
