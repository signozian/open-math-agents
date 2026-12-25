import LawExtension

/-!
An insertion estimate on exact masses iterates through all sizes.
The masses may depend on a test that is positive only above a fixed set.
-/
noncomputable section
namespace Joint251
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def above (S : Finset ι) (t : ℕ) : Finset (Finset ι) :=
  univ.filter fun T => S ⊆ T ∧ T.card = t

@[simp] theorem mem_above {S T : Finset ι} {t : ℕ} :
    T ∈ above S t ↔ S ⊆ T ∧ T.card = t := by simp [above]

@[simp] theorem same_level (S : Finset ι) : above S S.card = {S} := by
  ext T
  rw [mem_above,mem_singleton]
  exact ⟨fun ⟨h,e⟩ => (eq_of_subset_of_card_le h e.le).symm, by rintro rfl; simp⟩

theorem between_count {S T : Finset ι} (sub : S ⊆ T) (t : ℕ) (st : S.card ≤ t) :
    ((above S t).filter (· ⊆ T)).card = (T.card-S.card).choose (t-S.card) := by
  rw [← card_filter_powersetCard_subset S T t sub st]
  congr 1
  ext U
  simp only [mem_filter,mem_above,mem_powersetCard]
  tauto

theorem step_count (S : Finset ι) (n : ℕ) (D : Finset ι → ℝ) :
    (∑ U ∈ above S (S.card+n), ∑ T ∈ above U (U.card+1), D T) =
      ((n:ℝ)+1) * ∑ T ∈ above S (S.card+n+1), D T := by
  let v := above S (S.card+n+1)
  have step (U : Finset ι) (h : U ∈ above S (S.card+n)) :
      above U (U.card+1) = v.filter (U ⊆ ·) := by
    obtain ⟨su,hu⟩ := mem_above.mp h
    ext T
    simp only [v,mem_filter,mem_above,hu]
    exact ⟨fun ⟨a,b⟩ => ⟨⟨su.trans a,b⟩,a⟩,fun ⟨⟨_,b⟩,a⟩ => ⟨a,b⟩⟩
  calc
    _ = ∑ U ∈ above S (S.card+n), ∑ T ∈ v, if U ⊆ T then D T else 0 := by
      apply sum_congr rfl
      intro U h
      rw [step U h, sum_filter]
    _ = _ := by
      rw [sum_comm,mul_sum]
      refine sum_congr rfl fun T h => ?_
      obtain ⟨sub,ht⟩ := mem_above.mp h
      rw [← sum_filter,sum_const,between_count sub _ (by omega),ht,
        show S.card+n+1-S.card = n+1 by omega,Nat.add_sub_cancel_left,Nat.choose_succ_self_right]
      simp

theorem iterate_bound (S : Finset ι) (t : ℕ) (st : S.card ≤ t)
    (D : Finset ι → ℝ) (l : ℝ) (hl : 0 ≤ l)
    (ins : ∀ U, S ⊆ U → (∑ T ∈ above U (U.card+1), D T) ≤ l * D U) :
    (∑ T ∈ above S t, D T) ≤ l^(t-S.card)/(Nat.factorial (t-S.card):ℝ) * D S := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le st
  clear st
  rw [Nat.add_sub_cancel_left]
  induction n with
  | zero => simp
  | succ n ih =>
    have pos : 0 < (n:ℝ)+1 := by positivity
    apply le_of_mul_le_mul_left _ pos
    rw [← Nat.add_assoc,← step_count]
    calc
      _ ≤ ∑ U ∈ above S (S.card+n), l * D U :=
        sum_le_sum fun U h => ins U (mem_above.mp h).1
      _ ≤ l * (l^n / (Nat.factorial n:ℝ) * D S) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left ih hl
      _ = _ := by
        rw [Nat.factorial_succ,pow_succ]
        push_cast
        have h : 0 < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
        field_simp

end Joint251
#print axioms Joint251.iterate_bound
