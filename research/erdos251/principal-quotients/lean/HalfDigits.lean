import BackwardSaw

/-!
One backward pair uses zero in the high position and the integer
part of half the digit in the low position. Both restore the
required floor exactly.
-/
noncomputable section
namespace Principal251
open Finset
open Classical

variable {a b : ℝ} {j h l : ℕ}

theorem low_interval (p : UnitStep a) (q : UnitStep b) (e : 1/a=j+b)
    {u : ℝ} (s : -b/2 ≤ u) (t : u ≤ 0) :
    let v := a*(((j/2:ℕ):ℝ)-u)
    0 ≤ v ∧ v ≤ 1/2 ∧ 1-2*a ≤ 2*v := by
  have r : 1 = a*(j+b) := by rw [← e,mul_one_div,div_self p.1.ne']
  have c : 2*(((j/2:ℕ):ℝ)) ≤ j := by exact_mod_cast (show 2*(j/2) ≤ j by omega)
  have d : (j:ℝ) ≤ 2*(((j/2:ℕ):ℝ))+1 :=
    by exact_mod_cast (show j ≤ 2*(j/2)+1 by omega)
  have u₁ := mul_le_mul_of_nonneg_left (by linarith only [c,s] :
    2*(((j/2:ℕ):ℝ)-u) ≤ j+b) p.1.le
  have u₂ := mul_le_mul_of_nonneg_left (by linarith only [d,t,q.2] :
    (j:ℝ)+b-2 ≤ 2*(((j/2:ℕ):ℝ)-u)) p.1.le
  refine ⟨mul_nonneg p.1.le (sub_nonneg.mpr (t.trans (Nat.cast_nonneg _))),?_,?_⟩
  · linarith only [r,u₁]
  linarith only [r,u₂]

theorem restore_high (p : UnitStep a) (q : UnitStep b) (e : 1/a=j+b)
    (f : PairFits b h l) :
    let H := restore j b l 0
    turn a 0 H = l ∧ -a/2 ≤ residue a H ∧ residue a H ≤ 0 := by
  let H := restore j b l 0
  have d := restore_eq p q e l 0
  rw [Nat.cast_zero] at d
  have c := mul_le_mul_of_nonneg_left f.2.2.2 p.1.le
  have y := mul_nonneg p.1.le f.2.2.1
  have s : -a/2 ≤ (H:ℝ)*a-l := by dsimp [H];linarith only [c,d]
  have t : (H:ℝ)*a-l ≤ 0 := by dsimp [H];linarith only [y,d]
  obtain ⟨v,w⟩ := turn_exact p l s (by linarith only [p.2,t])
  exact ⟨v,w.symm ▸ s,w.symm ▸ t⟩

theorem restore_low (p : UnitStep a) (q : UnitStep b) (e : 1/a=j+b)
    (f : PairFits b h l) :
    let L := restore j b h (j/2)
    turn a 0 L = h ∧ 0 ≤ residue a L ∧ residue a L ≤ 1/2 ∧
      1-2*a ≤ 2*residue a L := by
  let L := restore j b h (j/2)
  have d : (L:ℝ)*a-h = a*(((j/2:ℕ):ℝ)-residue b h) := restore_eq p q e h _
  have k := low_interval p q e f.1 f.2.1
  dsimp only at k
  rw [← d] at k
  obtain ⟨v,w⟩ := turn_exact p h (by linarith only [p.1,k.1] : -a/2 ≤ (L:ℝ)*a-h)
    (by linarith only [p.2,k.2.1])
  exact ⟨v,w.symm ▸ k⟩

end Principal251
#print axioms Principal251.low_interval
#print axioms Principal251.restore_high
#print axioms Principal251.restore_low
