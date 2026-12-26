import LastOmission

/-!
For a fixed denominator, a bounded number of early omissions
eventually produces no finite hits if the full sum is irrational.
-/
noncomputable section
namespace Zero251
open Finset Filter Erase251 Remote251

variable {d : ℕ}

theorem order_margin (hd : 0 < d) (hx : Irrational classicalTotal) (r : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ A : Finset ℕ, A.card ≤ r → ∀ m : ℕ, A ⊆ range m →
      ∀ z : ℤ, ε ≤ |(d:ℝ)*front A m-z| := by
  induction r with
  | zero =>
    refine ⟨_,margin_positive (hx.natCast_mul hd.ne'),?_⟩
    intro A ha m hm z
    have e : A = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero ha)
    have f : front A m = classicalTotal := by
      rw [e,stable_end (empty_subset (range m)) (empty_subset (range 0)),front_zero]
    rw [f]
    exact away _ _
  | succ r ih =>
    obtain ⟨ε,he,apart⟩ := ih
    obtain ⟨N,small⟩ := eventually_atTop.mp
      ((small_late d (r+1)).eventually_lt_const (half_pos he))
    obtain ⟨B,_,best⟩ := exists_min_image (range N).powerset
      (fun C => margin ((d:ℝ)*front C N)) ⟨∅,mem_powerset.mpr (empty_subset _)⟩
    refine ⟨min (margin ((d:ℝ)*front B N)) (ε/2),lt_min
      (margin_positive (every_front hd hx _ _)) (half_pos he),?_⟩
    intro A ha m hm z
    by_cases sub : A ⊆ range N
    · rw [stable_end hm sub]
      exact (min_le_left _ _).trans ((best A (mem_powerset.mpr sub)).trans (away _ z))
    obtain ⟨j,hj,high⟩ := not_subset.mp sub
    have ne : A.Nonempty := ⟨j,hj⟩
    let i := A.max' ne
    have l : N ≤ i := (le_of_not_gt (mt mem_range.mpr high)).trans (A.le_max' j hj)
    have a : (A.erase i).card ≤ r := by
      rw [card_erase_of_mem (A.max'_mem ne)]
      omega
    obtain ⟨eq,inside⟩ := removal hm ne
    have s := apart (A.erase i) a i inside z
    have diff := (mul_le_mul_of_nonneg_left (late_bound ha i)
      (Nat.cast_nonneg (α:=ℝ) d)).trans_lt (small i l)
    have pos : 0 ≤ (d:ℝ)*(G i/2^(kept A i)) :=
      mul_nonneg (Nat.cast_nonneg _) (div_nonneg (G_nonneg _) (by positivity))
    have t := abs_sub_le ((d:ℝ)*front (A.erase i) i) ((d:ℝ)*front A m) z
    have e : (d:ℝ)*front (A.erase i) i - d*front A m = -(d:ℝ)*(G i/2^(kept A i)) := by
      rw [eq]
      change (d:ℝ)*front (A.erase i) i - d*(front (A.erase i) i+G i/2^(kept A i)) = _
      ring
    rw [e,neg_mul,abs_neg,abs_of_nonneg pos] at t
    exact (min_le_right _ _).trans (by linarith only [t,s,diff])

theorem orders_disappear (hd : 0 < d) (hx : Irrational classicalTotal) (r : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ range n → A.card ≤ r → ¬ Hit n d A := by
  obtain ⟨ε,he,apart⟩ := order_margin hd hx r
  filter_upwards [(loss_limit d).eventually_lt_const he,eventually_ge_atTop r] with n l hn
  intro A sub ha hit
  obtain ⟨z,hz⟩ := hit
  have u : A ⊆ range (2*n) := sub.trans (range_mono (by omega))
  have a : n ≤ kept A (2*n) := by rw [kept_eq _ _ u]; omega
  have f := apart A ha (2*n) u z
  obtain ⟨low,high⟩ := stop_cap A n
  have up := mul_le_mul_of_nonneg_left (high.trans
    (mul_le_mul_of_nonneg_left (radius_anti a) (Nat.cast_nonneg (α:=ℝ) _))) (Nat.cast_nonneg (α:=ℝ) d)
  have x := mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) low
  have p : 0 ≤ (d:ℝ)*cap n*radius n :=
    mul_nonneg (by positivity) (radius_pos _).le
  have c := abs_le.mp hz
  unfold loss at l
  apply l.not_ge
  apply f.trans
  rw [abs_le]
  constructor <;> linarith only [x,up,p,c,radius_pos n]

end Zero251
#print axioms Zero251.order_margin
#print axioms Zero251.orders_disappear
