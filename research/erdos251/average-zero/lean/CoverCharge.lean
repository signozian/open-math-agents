import SeparateSum

/-!
Pass from the doubled tolerance to a common set of right endpoints.
The branch estimate holds even for a partial assignment of masks.
-/
noncomputable section
namespace Average251
open Finset Remote251 Erase251 Zero251 Limit251
open Classical

variable {n i : ℕ} {A E : Finset ℕ} {C : Finset ℝ} {D : ℝ}

def covered (n : ℕ) (C : Finset ℝ) (A : Finset ℕ) : Prop :=
  ∃ c ∈ C, |truncated A (2*n)-c| ≤ radius n/4

def charge (n : ℕ) (c : ℝ) (A : Finset ℕ) : ℝ :=
  share (refSum n) (c+radius n/4) A n

theorem has_charge (h : 1/2 ≤ base (refSum n) n) (s : A ⊆ range n)
    (u : covered n C A) : ∃ c ∈ C, charge n c A = 1 := by
  obtain ⟨c,v,z⟩ := u
  obtain ⟨l,r⟩ := abs_le.mp z
  have a : 0 ≤ c+radius n/4 - truncated A (2*n) := by linarith only [r]
  have b : c+radius n/4 - truncated A (2*n) ≤ radius n/2 := by linarith only [l]
  have p : 0 < base (refSum n) n := by linarith only [h]
  refine ⟨c,v,?_⟩
  rw [charge,share,terminal_offset s]
  apply psi_unit (div_nonneg (mul_nonneg (by positivity) a) p.le)
  rw [div_le_one p,mul_comm]
  have e := b.trans (div_le_div_of_nonneg_right (radius_anti (kept_small A n)) (by norm_num))
  rw [show radius (kept A n)/2 = (1/2)/2^(kept A n) by rw [radius,div_right_comm]] at e
  exact ((le_div_iff₀ (by positivity)).mp e).trans h

theorem cover_weight (h : 1/2 ≤ base (refSum n) n)
    {T U : Finset (Finset ℕ)} {f : Finset ℕ → ℝ}
    (s : T ⊆ U) (p : ∀ A ∈ U, 0 ≤ f A)
    (all : ∀ A ∈ T, A ⊆ range n ∧ covered n C A) :
    ∑ A ∈ T, f A ≤ ∑ c ∈ C, ∑ A ∈ U, f A * charge n c A := by
  rw [sum_comm]
  have z (A : Finset ℕ) (ha : A ∈ U) (c : ℝ) (_ : c ∈ C) :
      0 ≤ f A * charge n c A := mul_nonneg (p A ha) (psi_pos _)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg s (fun A ha _ => sum_nonneg (z A ha)))
  apply sum_le_sum
  intro A ha
  obtain ⟨c,hc,v⟩ := has_charge h (all A ha).1 (all A ha).2
  have w := single_le_sum (z A (s ha)) hc
  rwa [v,mul_one] at w

theorem start_total (h : 0 < base (refSum n) i) (p : 0 < D)
    (sep : apart C D) (E : Finset ℕ) :
    (∑ c ∈ C, share (refSum n) (c+radius n/4) E i) ≤
      1+4*(D*base (refSum n) i/2^(kept E i)) := by
  apply separated_sum (by positivity) (fun c =>
    offset E (refSum n) (c+radius n/4) i / base (refSum n) i)
  intro c hc d hd lt
  apply (sep c hc d hd lt).trans
  apply le_of_eq
  unfold offset
  simp only [expand_walk]
  field_simp
  ring

end Average251
#print axioms Average251.has_charge
#print axioms Average251.cover_weight
#print axioms Average251.start_total
