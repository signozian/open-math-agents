import AnchorAgreement

/-!
Group the light masks by the number of labels kept before the
reserved run. All omissions on either side are permitted.
-/
noncomputable section
namespace Average251
open Finset Remote251 Erase251 Zero251 Limit251
open Classical

variable {n i k t : ℕ} {F : Finset (Finset ℕ)}

theorem locked_row (s : Anchor i) (hn : 42000000000000000 ≤ n)
    (r : k ≤ 2048) (b : Ceiling n k F) (p : onList n F) (a : light n F)
    (l : locked i F) (e : ∀ A ∈ F, kept A i = t) :
    (∑ A ∈ F, weight (refSum n) A) ≤ (2:ℝ)^11 * 2^(k-1120) := by
  have c (A : Finset ℕ) (h : A ∈ F) : (paid n A).card ≤ 172032 :=
    paid_card (by omega) (p A h) (a A h)
  have d (A : Finset ℕ) (h : A ∈ F) : 2^1120 ≤ core n A :=
    (anchor_denominator s hn r (b A h) (c A h) (l A h)).le
  have z := narrow_apart (i:=i) b d (fun A ha E he =>
    ⟨anchor_agree s hn r (b A ha) (b E he) (c A ha) (c E he)
      (l A ha) (l E he), (e A ha).trans (e E he).symm⟩)
  apply (linear_total (by omega : 32 ≤ n) (by positivity) z (fits_image p)).trans
  linarith only [one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n:=k-1120)]

set_option exponentiation.threshold 2048 in
theorem locked_light (s : Anchor i) (hn : 42000000000000000 ≤ n)
    (r : k ≤ 2048) (b : Ceiling n k F) (p : onList n F) (a : light n F)
    (l : locked i F) :
    (∑ A ∈ F, weight (refSum n) A) ≤ rate k 1053 := by
  rcases F.eq_empty_or_nonempty with e|ne
  · rw [e,sum_empty,rate]
    positivity
  obtain ⟨A,ha⟩ := ne
  have u : 1120 ≤ k := by
    have z := anchor_denominator s hn r (b A ha)
      (paid_card (by omega) (p A ha) (a A ha)) (l A ha)
    have q := z.trans_le ((core_le _ _).trans (b A ha))
    by_contra! h
    exact q.not_ge (Nat.pow_le_pow_right (by decide) h.le)
  let P := fun t (E : Finset ℕ) => kept E i = t
  have all (E : Finset ℕ) (_ : E ∈ F) : ∃ t ∈ range (i+1), P t E :=
    ⟨kept E i,mem_range.mpr (Nat.lt_succ_of_le (kept_small E i)),rfl⟩
  have val (t : ℕ) (_ : t ∈ range (i+1)) :
      (∑ E ∈ F with P t E, weight (refSum n) E) ≤ (2:ℝ)^11 * 2^(k-1120) :=
    locked_row (t:=t) s hn r (fun E h => b E (mem_filter.mp h).1)
      (fun E h => p E (mem_filter.mp h).1)
      (fun E h => a E (mem_filter.mp h).1)
      (fun E h => l E (mem_filter.mp h).1)
      (fun _ h => (mem_filter.mp h).2)
  have z := s.1.rank.2
  have sz : ((range (i+1)).card:ℝ) ≤ 2^56 := by
    rw [card_range]
    exact_mod_cast (show i+1 ≤ 2^56 by omega)
  apply (count_groups _ (by omega : 32 ≤ n) p P all val).trans
  apply le_trans (mul_le_mul_of_nonneg_right sz (by positivity))
  rw [rate,le_div_iff₀ (by positivity),← mul_assoc,← pow_add,← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

end Average251
#print axioms Average251.locked_row
#print axioms Average251.locked_light
