import MeasuredNode
import FamilyRate

/-!
Every light mask uses some unaltered measured block. At a fixed
block and clock, the reciprocal mesh is reduced by 7296 bits.
-/
noncomputable section
namespace Average251
open Finset Remote251 Erase251 Zero251 Limit251
open Classical

variable {n k j t : ℕ} {F : Finset (Finset ℕ)}

def light (n : ℕ) (F : Finset (Finset ℕ)) :=
  ∀ A ∈ F, cost (refSum n) A ≤ 10752

def rate (k s : ℕ) : ℝ := (2:ℝ)^k / 2^s

theorem single_block (g : Measured) (hn : 2^32 ≤ n) (r : k ≤ 14592)
    (s : onList n F) (b : Ceiling n k F) (u : Unison n F)
    (c : light n F) (hj : j ∈ strips) (v : ∀ A ∈ F, usesBlock j t A) :
    (∑ A ∈ F, weight (refSum n) A) ≤ (2:ℝ)^11 * 2^(k-7296) := by
  have a : ∀ A ∈ F, 2^7296 ≤ core n A :=
    fun A h => (large_core g hn r (b A h) (s A h) (c A h)).le
  have w (A : Finset ℕ) (ha : A ∈ F) : (paid n A).card ≤ 172032 :=
    low_paid hn (s A ha) (c A ha)
  have z := narrow_apart (i:=start j) b a (fun A ha E he =>
    ⟨match_block hn r hj (b A ha) (b E he) (w A ha) (w E he)
      (v A ha).1 (v E he).1 (u A ha E he), (v A ha).2.trans (v E he).2.symm⟩)
  apply (linear_total (by omega : 32 ≤ n) (by positivity) z (fits_image s)).trans
  linarith only [one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n:=k-7296)]

def addresses := strips ×ˢ range (2^32)

theorem address_count : (addresses.card:ℝ) ≤ 2^50 := by
  rw [addresses,card_product,card_range,strips,Nat.card_Ico]
  exact_mod_cast (show (262144-300)*2^32 ≤ (2:ℕ)^50 by decide)

theorem coord_mem (x : ℕ × ℕ) :
    x ∈ addresses ↔ x.1 ∈ strips ∧ x.2 < 2^32 := by
  unfold addresses
  rw [mem_product,mem_range]

set_option exponentiation.threshold 7500 in
theorem light_rate_aux (L : Finset (ℕ × ℕ))
    (coord : ∀ x, x ∈ L ↔ x.1 ∈ strips ∧ x.2 < 2^32)
    (sz : (L.card:ℝ) ≤ 2^50) (g : Measured) (hn : 2^32 ≤ n) (r : k ≤ 14592)
    (s : onList n F) (b : Ceiling n k F) (u : Unison n F) (c : light n F) :
    (∑ A ∈ F, weight (refSum n) A) ≤ rate k 7235 := by
  rcases F.eq_empty_or_nonempty with e|ne
  · rw [e,sum_empty,rate]
    positivity
  obtain ⟨A,ha⟩ := ne
  have l : 7296 ≤ k := by
    have q := (large_core g hn r (b A ha) (s A ha) (c A ha)).trans_le
      ((core_le _ _).trans (b A ha))
    by_contra! h
    exact q.not_ge (Nat.pow_le_pow_right (by decide) h.le)
  let P := fun x : ℕ × ℕ => usesBlock x.1 x.2
  have all (E : Finset ℕ) (he : E ∈ F) : ∃ x ∈ L, P x E := by
    obtain ⟨j,hj,e⟩ := light_strip g hn (s E he) (c E he)
    have z := (ends hj).2
    have a := kept_small E (start j)
    exact ⟨(j,kept E (start j)),(coord (j,kept E (start j))).mpr ⟨hj,(by change kept E (start j) < 2^32; omega)⟩,e,rfl⟩
  have val (x : ℕ × ℕ) (hx : x ∈ L) :
      (∑ E ∈ F with P x E, weight (refSum n) E) ≤ (2:ℝ)^11 * 2^(k-7296) := by
    exact single_block (j:=x.1) (t:=x.2) g hn r
      (fun E e => s E (mem_filter.mp e).1) (fun E e => b E (mem_filter.mp e).1)
      (fun E e G u' => u E (mem_filter.mp e).1 G (mem_filter.mp u').1)
      (fun E e => c E (mem_filter.mp e).1) ((coord x).mp hx).1
      (fun _ e => (mem_filter.mp e).2)
  apply (count_groups L (by omega : 32 ≤ n) s P all val).trans
  apply le_trans (mul_le_mul_of_nonneg_right sz (by positivity))
  rw [rate,le_div_iff₀ (by positivity),← mul_assoc,← pow_add,← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem light_rate (g : Measured) (hn : 2^32 ≤ n) (r : k ≤ 14592)
    (s : onList n F) (b : Ceiling n k F) (u : Unison n F) (c : light n F) :
    (∑ A ∈ F, weight (refSum n) A) ≤ rate k 7235 :=
  light_rate_aux addresses coord_mem address_count g hn r s b u c

end Average251
#print axioms Average251.single_block
#print axioms Average251.address_count
#print axioms Average251.light_rate
