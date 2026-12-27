import CountExceptions
import ExactOrigin

/-!
On every ordinary scale the finite band has very few multipliers
with a positive-order hit. In the upper dyadic half the conclusion
includes the unedited list.
-/
noncomputable section
namespace Interval251
open Finset Remote251 Erase251 Zero251 Limit251 Average251
open Classical

def edited (n L U : ℕ) := support n L U ((range n).powerset.erase ∅)

def allowance (t : ℕ) := (3+5*(57*t+1)*(251*t+1))*2^(194*t)

variable {t L U m : ℕ} {F : Finset (Finset ℕ)}

theorem sparse_ranges (h : 64 ≤ t) (g : ¬exceptional t)
    (p : 2^(250*t) ≤ L) (l : L ≤ U) (u : U < 2^(251*t)) (v : U ≤ 2*L)
    (s : F ⊆ (range (251*t)).powerset)
    (d : ∀ A ∈ F, (2:ℝ)^(251*t) ≤ 6*2^A.card*L*reference (2*(251*t))) :
    (support (251*t) L U F).card ≤ allowance t := by
  have sub : support (251*t) L U F ⊆ support (251*t) L U (awayMasks (251*t) (57*t)) := by
    intro m hm
    obtain ⟨i,j,A,a,r⟩ := support_iff.mp hm
    have x := s a
    have b : 2^(57*t) < first (251*t) A := by
      by_contra! e
      apply g (make_exception h (p.trans i) (j.trans_lt u) (mem_powerset.mp x) r e _)
      have z : 0 ≤ reference (2*(251*t)) := (by norm_num : (0:ℝ) ≤ 1).trans (finite_one h)
      apply (d A a).trans
      gcongr
    exact support_iff.mpr ⟨i,j,A,mem_filter.mpr ⟨x,b⟩,r⟩
  exact (card_le_card sub).trans (ratio_support (lt_of_lt_of_le (by positivity) p) l u v)

theorem atBand.ratio (h : 64 ≤ t) (a : atBand (251*t) L) (b : atBand (251*t) U) :
    U ≤ 2*L := by
  have q : (0:ℝ) < reference (2*(251*t)) := lt_of_lt_of_le (by norm_num) (finite_one h)
  have l : (U:ℝ) ≤ 2*L := by
    apply le_of_mul_le_mul_right _ q
    linarith only [a.2,b.1,mul_nonneg (Nat.cast_nonneg (α:=ℝ) L) q.le]
  exact_mod_cast l

theorem sparse_band (h : 64 ≤ t) (g : ¬exceptional t)
    (a : atBand (251*t) L) (b : atBand (251*t) U) (l : L ≤ U) :
    (edited (251*t) L U).card ≤ allowance t :=
  sparse_ranges h g (a.large h) l (b.small h) (a.ratio h b) (erase_subset _ _)
    (fun _ y => band_nonempty h a (mem_erase.mp y).1)

theorem sparse_upper (h : 64 ≤ t) (g : ¬exceptional t) (a : 2^(251*t) ≤ 2*L)
    (l : L ≤ U) (u : U < 2^(251*t)) :
    (allHits (251*t) L U).card ≤ allowance t := by
  have p : 2*2^(250*t) ≤ 2^(251*t) := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply sparse_ranges h g (by omega) l u (by omega) (Subset.refl _)
  intro A _
  apply (by exact_mod_cast a : (2:ℝ)^(251*t) ≤ 2*L).trans
  have y : (2:ℝ) ≤ 6*2^A.card := by
    linarith only [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=A.card)]
  exact (mul_le_mul_of_nonneg_right y (Nat.cast_nonneg _)).trans
    (le_mul_of_one_le_right (by positivity) (finite_one h))

end Interval251
#print axioms Interval251.sparse_ranges
#print axioms Interval251.atBand.ratio
#print axioms Interval251.sparse_band
#print axioms Interval251.sparse_upper
