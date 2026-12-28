import PlaceBand

/-!
The number of bad blocks is bounded by the individual multiplier
count. This supplies many simultaneous intervals without even
one edited hit and a corresponding criterion for the full family.
-/
noncomputable section
namespace Interval251
open Finset Remote251 Erase251 Zero251 Limit251 Average251
open Classical

def clean (t x : ℕ) : Prop :=
  ∀ m ∈ Ico x (x+2^(55*t)), ∀ A ⊆ range (251*t), Hit (251*t) m A → A = ∅

def within (t x : ℕ) : Prop := start t ≤ x ∧ x+2^(55*t) ≤ stopAt t

def BandGap (t : ℕ) : Prop :=
  ∃ x, within t x ∧ emptyRun (251*t) x (2^(55*t))

variable {t m x : ℕ}

theorem affordable (h : 64 ≤ t) : allowance t < 2^(195*t) := by
  have a := Nat.mul_lt_mul_of_pos_right (polynomial_cost h)
    (by positivity : 0 < 2^(194*t))
  rwa [← pow_add,show t+194*t=195*t by omega] at a

theorem block_length (t : ℕ) : 2^(195*t)*2^(55*t) = (2:ℕ)^(250*t) := by
  rw [← pow_add,show 195*t+55*t=250*t by omega]

theorem within.member (s : within t x) (h : 64 ≤ t) (a : m ∈ Ico x (x+2^(55*t))) :
    atBand (251*t) m := by
  obtain ⟨l,r⟩ := s
  obtain ⟨p,q⟩ := mem_Ico.mp a
  exact in_band h (by omega) (by omega)

theorem clean_block (h : 64 ≤ t) (g : ¬exceptional t) :
    ∃ x, within t x ∧ clean t x := by
  obtain ⟨r,s,v⟩ := whole_block _ (by positivity : 0 < 2^(55*t))
    ((edited_bound h g).trans_lt (affordable h)) (start t)
  have y := Nat.mul_le_mul_right (2^(55*t)) (show r+1 ≤ 2^(195*t) from s)
  rw [Nat.succ_mul,block_length t] at y
  let x := start t+r*2^(55*t)
  have l : start t ≤ x := Nat.le_add_right _ _
  have u : x+2^(55*t) ≤ stopAt t := by unfold x stopAt;omega
  refine ⟨x,⟨l,u⟩,?_⟩
  intro m hm A a b
  by_contra e
  obtain ⟨c,d⟩ := mem_Ico.mp hm
  exact v m hm (support_iff.mpr ⟨by omega,by omega,A,
    mem_erase.mpr ⟨e,mem_powerset.mpr a⟩,b⟩)

theorem good_block (h : 64 ≤ t) (g : good classicalTotal t) : BandGap t := by
  have a := in_band h le_rfl (ordered t)
  have b := in_band h (ordered t) le_rfl
  have r := all_estimate h g (a.large h) (ordered t) (b.small h) (a.ratio h b)
  have e : start t+2^(195*t)*2^(55*t) = stopAt t := by rw [block_length,stopAt]
  obtain ⟨i,z,f⟩ := whole_block _ (by positivity : 0 < 2^(55*t))
    (r.trans_lt (affordable h)) (start t)
  have k := Nat.mul_le_mul_right (2^(55*t)) (show i+1 ≤ 2^(195*t) from z)
  rw [Nat.succ_mul] at k
  refine ⟨start t+i*2^(55*t),⟨by omega,by omega⟩,?_⟩
  intro m hm A s hit
  obtain ⟨c,d⟩ := mem_Ico.mp hm
  exact f m hm (support_iff.mpr ⟨by omega,by omega,A,mem_powerset.mpr s,hit⟩)

end Interval251
#print axioms Interval251.affordable
#print axioms Interval251.block_length
#print axioms Interval251.within.member
#print axioms Interval251.clean_block
#print axioms Interval251.good_block
