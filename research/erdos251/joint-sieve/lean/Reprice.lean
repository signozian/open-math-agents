import Upward

/-!
Redistribute the excess mass by a single signed table of numbers.
The interpolation constraint protects all joint inclusion statistics.
The debit constraint protects positivity separately on each face.
-/
noncomputable section
namespace Joint251
open Finset

structure Table (K R q : ℕ) (l : ℝ) where
  c : ℕ → ℕ → ℝ
  reproduce : ∀ t ∈ Ioc R K, ∀ h ≤ q,
    (∑ j ∈ Icc h R, ((t-h).choose (j-h):ℝ) * c t j) = 1
  debit : ∀ j ≤ R,
    (∑ t ∈ Ioc R K, max (-c t j) 0 * (l^(t-j)/(Nat.factorial (t-j):ℝ))) ≤ 1

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R q : ℕ} {l : ℝ}

def joint (J : Finset ι) (D : Finset ι → ℝ) :=
  ∑ T ∈ univ.filter (J ⊆ ·), D T

def adjust (P : Table (Fintype.card ι) R q l) (D : Finset ι → ℝ) (S : Finset ι) :=
  if S.card ≤ R then
    D S + ∑ t ∈ Ioc R (Fintype.card ι), P.c t S.card * ∑ T ∈ above S t, D T
  else 0

theorem adjust_pos (P : Table (Fintype.card ι) R q l) (hl : 0 ≤ l)
    (D : Finset ι → ℝ) (S : Finset ι)
    (pos : ∀ U, S ⊆ U → 0 ≤ D U)
    (ins : ∀ U, S ⊆ U → (∑ T ∈ above U (U.card+1), D T) ≤ l * D U) :
    0 ≤ adjust P D S := by
  unfold adjust
  split
  case isFalse => exact le_rfl
  case isTrue hs =>
    let b (t : ℕ) := max (-P.c t S.card) 0
    let a (t : ℕ) := l^(t-S.card)/(Nat.factorial (t-S.card):ℝ)
    have est (t : ℕ) (ht : t ∈ Ioc R (Fintype.card ι)) :
        -(P.c t S.card * ∑ T ∈ above S t, D T) ≤ b t * a t * D S := by
      have step := iterate_bound S t (hs.trans (mem_Ioc.mp ht).1.le) D l hl ins
      rw [← neg_mul,mul_assoc]
      exact (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (sum_nonneg fun U h => pos U (mem_above.mp h).1)).trans
          (mul_le_mul_of_nonneg_left step (le_max_right _ _))
    have expense : (∑ t ∈ Ioc R (Fintype.card ι), b t * a t * D S) ≤ D S := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left (pos S (Subset.refl _)) (P.debit S.card hs)
    have up := (sum_le_sum est).trans expense
    rw [sum_neg_distrib] at up
    exact neg_le_iff_add_nonneg.mp up

theorem middle_sum (J : Finset ι) (j t : ℕ) (hj : J.card ≤ j) (D : Finset ι → ℝ) :
    (∑ U ∈ above J j, ∑ T ∈ above U t, D T) =
      ((t-J.card).choose (j-J.card):ℝ) * ∑ T ∈ above J t, D T := by
  have step (U : Finset ι) (h : U ∈ above J j) :
      above U t = (above J t).filter (U ⊆ ·) := by
    have ju := (mem_above.mp h).1
    ext T
    simp only [mem_filter,mem_above]
    exact ⟨fun ⟨a,b⟩ => ⟨⟨ju.trans a,b⟩,a⟩,fun ⟨⟨_,b⟩,a⟩ => ⟨a,b⟩⟩
  calc
    _ = ∑ U ∈ above J j, ∑ T ∈ above J t, if U ⊆ T then D T else 0 := by
      apply sum_congr rfl
      intro U h
      rw [step U h, sum_filter]
    _ = _ := by
      rw [sum_comm,mul_sum]
      refine sum_congr rfl fun T h => ?_
      obtain ⟨sub,ht⟩ := mem_above.mp h
      rw [← sum_filter,sum_const,between_count sub j hj,ht,nsmul_eq_mul]

theorem joint_split (J : Finset ι) (D : Finset ι → ℝ) :
    joint J D = (∑ j ∈ Icc J.card R, ∑ U ∈ above J j, D U) +
      ∑ t ∈ Ioc R (Fintype.card ι), ∑ T ∈ above J t, D T := by
  let rows := univ.filter (J ⊆ ·)
  have low (U : Finset ι) (hu : U ∈ rows.filter (fun T => T.card ≤ R)) :
      U.card ∈ Icc J.card R :=
    mem_Icc.mpr ⟨card_le_card (mem_filter.mp (mem_filter.mp hu).1).2,(mem_filter.mp hu).2⟩
  have high (U : Finset ι) (hu : U ∈ rows.filter (fun T => ¬ T.card ≤ R)) :
      U.card ∈ Ioc R (Fintype.card ι) :=
    mem_Ioc.mpr ⟨lt_of_not_ge (mem_filter.mp hu).2,card_le_univ _⟩
  change (∑ T ∈ rows, D T) = _
  rw [← sum_filter_add_sum_filter_not rows (fun T => T.card ≤ R),
    ← sum_fiberwise_of_maps_to (g := card) low D,← sum_fiberwise_of_maps_to (g := card) high D]
  congr 1
  · refine sum_congr rfl fun j hj => ?_
    congr 1
    ext U
    simp only [rows,mem_filter,mem_above,mem_univ,true_and]
    exact ⟨fun ⟨⟨a,_⟩,e⟩ => ⟨a,e⟩,fun ⟨a,e⟩ => ⟨⟨a,e.le.trans (mem_Icc.mp hj).2⟩,e⟩⟩
  · refine sum_congr rfl fun t ht => ?_
    congr 1
    ext U
    simp only [rows,mem_filter,mem_above,mem_univ,true_and]
    exact ⟨fun ⟨⟨a,_⟩,e⟩ => ⟨a,e⟩,fun ⟨a,e⟩ =>
      ⟨⟨a,not_le.mpr ((mem_Ioc.mp ht).1.trans_le e.ge)⟩,e⟩⟩

theorem preserve (P : Table (Fintype.card ι) R q l)
    (D : Finset ι → ℝ) (J : Finset ι) (hj : J.card ≤ q) :
    joint J (adjust P D) = joint J D := by
  let K := Fintype.card ι
  have kill (t : ℕ) (ht : t ∈ Ioc R K) : (∑ T ∈ above J t, adjust P D T) = 0 := by
    apply sum_eq_zero
    intro T h
    rw [adjust,if_neg (not_le.mpr ((mem_Ioc.mp ht).1.trans_le (mem_above.mp h).2.ge))]
  have row (j : ℕ) (h : j ∈ Icc J.card R) :
      (∑ U ∈ above J j, adjust P D U) = (∑ U ∈ above J j, D U) +
      ∑ t ∈ Ioc R K, ((t-J.card).choose (j-J.card):ℝ) * P.c t j *
        ∑ T ∈ above J t, D T := by
    calc
      _ = ∑ U ∈ above J j, (D U + ∑ t ∈ Ioc R K, P.c t j * ∑ T ∈ above U t, D T) := by
        refine sum_congr rfl fun U hu => ?_
        rw [adjust,(mem_above.mp hu).2,if_pos (mem_Icc.mp h).2]
      _ = _ := by
        rw [sum_add_distrib]
        congr 1
        rw [sum_comm]
        apply sum_congr rfl
        intro t _
        rw [← mul_sum,middle_sum J j t (mem_Icc.mp h).1 D]
        ring
  rw [joint_split J,joint_split J D,sum_eq_zero kill,add_zero,
    sum_congr rfl row,sum_add_distrib]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun t ht => ?_
  rw [← sum_mul,P.reproduce t ht J.card hj,one_mul]

end Joint251
#print axioms Joint251.adjust_pos
#print axioms Joint251.preserve
