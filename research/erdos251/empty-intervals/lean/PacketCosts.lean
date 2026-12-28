import ShortPacking

/-!
Two upper bounds on the number of denominators and a count of
their multiples. No multiplicity bound for a single mask is used.
-/
noncomputable section
namespace Interval251
open Finset Remote251 Erase251 Zero251 Limit251 Average251
open Classical

variable {n L U e k b : ℕ}

theorem from_markers (l : 0 < L) (u : U ≤ 2^n) (e k : ℕ) :
    ((denomSet n L U e k).card:ℝ)*(4*L*2^e) ≤ 4*L*2^e+(2:ℝ)^(2*k) := by
  have z := denom_nodes n L U e k
  apply le_trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr z : ((denomSet n L U e k).card:ℝ) ≤ (nodeSet n L U e k).card)
    (by positivity : (0:ℝ) ≤ 4*L*2^e))
  apply real_packet (x:=reference n) (by positivity) (by positivity) (node_apart n L U e k)
  intro y hy
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hy
  obtain ⟨a,b,c⟩ := packet_shape ha
  have t := marker_radius l u (bin_inside n k A a) c
  rw [b] at t
  linarith only [t]

theorem from_masks (n L U e k : ℕ) :
    (denomSet n L U e k).card ≤ n.choose e := by
  have s : packet n L U e k ⊆ powersetCard e (range n) := by
    intro A ha
    obtain ⟨a,b,_⟩ := packet_shape ha
    exact mem_powersetCard.mpr ⟨bin_inside n k A a,b⟩
  exact card_image_le.trans ((card_le_card s).trans
    (by rw [card_powersetCard,card_range]))

def multiples (L U b : ℕ) := (Icc L U).filter (fun m => b ∣ m)

theorem multiple_cost (l : 0 < L) (b U : ℕ) :
    (multiples L U b).card * b ≤ U := by
  apply packed
  · intro m hm
    obtain ⟨w,a⟩ := mem_filter.mp hm
    obtain ⟨p,q⟩ := mem_Icc.mp w
    exact ⟨Nat.le_of_dvd (l.trans_le p) a,q⟩
  · intro m hm t ht v
    exact Nat.le_of_dvd (Nat.sub_pos_of_lt v)
      (Nat.dvd_sub (mem_filter.mp ht).2 (mem_filter.mp hm).2)

theorem through_denoms (l : 0 < L) (u : U ≤ 2^n) (e k : ℕ) :
    (support n L U (packet n L U e k)).card * 2^k ≤
      (denomSet n L U e k).card * (2*U) := by
  let D := denomSet n L U e k
  have sub : support n L U (packet n L U e k) ⊆ D.biUnion (multiples L U) := by
    intro m hm
    obtain ⟨a,b,A,s,h⟩ := support_iff.mp hm
    exact mem_biUnion.mpr ⟨first n A,mem_image_of_mem _ s,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨a,b⟩,hit_multiple (l.trans_le a) (b.trans u) h⟩⟩
  apply le_trans (Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le))
  rw [sum_mul]
  apply le_trans _ (show (∑ _ ∈ D, 2*U) ≤ D.card*(2*U) by simp)
  apply sum_le_sum
  intro b hb
  obtain ⟨A,s,rfl⟩ := mem_image.mp hb
  have w := Nat.mul_le_mul_left (multiples L U (first n A)).card (band_strict (packet_shape s).1).le
  apply w.trans
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ (multiple_cost l _ _)

end Interval251
#print axioms Interval251.from_markers
#print axioms Interval251.from_masks
#print axioms Interval251.multiple_cost
#print axioms Interval251.through_denoms
