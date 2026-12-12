import Remote

/-!
Geometric propagation of a large normalized tail. The inequalities
only use the recurrence, ordered locations and nonnegative heights.
The second inequality rules out many very tall points in a short span.
-/

noncomputable section
namespace Scales251
open Finset Remote251

structure Chain (x u : ℕ → ℝ) : Prop where
  ordered : Monotone x
  nonnegative : ∀ i, 0 ≤ u i
  advance : ∀ i, u (i+1) = 2*u i - (x (i+1)-x i)

variable {x u : ℕ → ℝ}

theorem prime_chain (h : ℝ) (hh : 0 < h) :
    Chain (fun i => (p i:ℝ)/h) (fun i => G i/h) := by
  constructor
  · intro i j hij
    exact div_le_div_of_nonneg_right (by exact_mod_cast p_strictMono.monotone hij) hh.le
  · intro i
    exact div_nonneg (G_pos i).le hh.le
  · intro i
    rw [G_succ,g,Nat.cast_sub (p_strictMono.monotone (Nat.le_succ i))]
    ring

theorem amplify (seq : Chain x u) (n k : ℕ) :
    (2:ℝ)^k*(u n-(x (n+k)-x n)) ≤ u (n+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have inc := sub_nonneg.mpr (seq.ordered (Nat.le_succ (n+k)))
    have growth := mul_le_mul_of_nonneg_right
      (show (1:ℝ) ≤ 2^(k+1) from one_le_pow₀ (by norm_num)) inc
    rw [pow_succ] at growth
    rw [← Nat.add_assoc,seq.advance,pow_succ]
    linarith only [ih,growth]

theorem total (seq : Chain x u) (n k : ℕ) :
    (∑ i ∈ range k, u (n+i)) = x (n+k)-x n + u (n+k)-u n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,← Nat.add_assoc,seq.advance,ih]
    ring

/-- All but the last m positions are in the prefix. -/
theorem prefix_amplify (seq : Chain x u) (n k m : ℕ) :
    (2:ℝ)^m*((∑ i ∈ range k,u (n+i)) - (x (n+k+m)-x n)) ≤ u (n+k+m) := by
  rw [total seq]
  apply le_trans _ (amplify seq (n+k) m)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [seq.nonnegative n]

theorem many_tall (seq : Chain x u) (n k m : ℕ) (Y : ℝ) (hy : 0 ≤ Y)
    (many : 2*m ≤ ((range (k+m)).filter (fun i => Y ≤ u (n+i))).card) :
    (2:ℝ)^m * (m*Y-(x (n+k+m)-x n)) ≤ u (n+k+m) := by
  let A := fun i => Y ≤ u (n+i)
  have cut : m ≤ ((range k).filter (fun i => Y ≤ u (n+i))).card := by
    have split : (range (k+m)).filter A ⊆ (range k).filter A ∪ Ico k (k+m) := by
      intro i hi
      obtain ⟨le,ok⟩ := mem_filter.mp hi
      have h := mem_range.mp le
      rcases lt_or_ge i k with l|l
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr l,ok⟩)
      · exact mem_union_right _ (mem_Ico.mpr ⟨l,h⟩)
    have count := (card_le_card split).trans (card_union_le _ _)
    rw [Nat.card_Ico] at count
    unfold A at count
    omega
  have lower : (m:ℝ)*Y ≤ ∑ i ∈ range k,u (n+i) := by
    let B := (range k).filter (fun i => Y ≤ u (n+i))
    have step : (m:ℝ)*Y ≤ B.card*Y :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast cut) hy
    refine step.trans ?_
    have eq : (B.card:ℝ)*Y = ∑ _i ∈ B,Y := by simp
    rw [eq]
    refine le_trans (sum_le_sum (s:=B) (g:=fun i => u (n+i))
      fun _ hi => (mem_filter.mp hi).2) ?_
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => seq.nonnegative (n+i)
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left' lower _) (by positivity)).trans
    (prefix_amplify seq n k m)
  where
    sub_le_sub_left' {u v : ℝ} (h : u ≤ v) (a : ℝ) : u-a ≤ v-a := by linarith

#print axioms Scales251.prime_chain
#print axioms Scales251.amplify
#print axioms Scales251.prefix_amplify
#print axioms Scales251.many_tall
end Scales251
