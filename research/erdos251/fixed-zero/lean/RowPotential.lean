import GapDynamics

/-!
A finite array of lower bounds. Column L covers every height at
least L. Even at that column, a height cannot fall by more than
the scaled prime gap. The two choices pay different costs.
-/
noncomputable section
namespace Zero251
open Remote251 Finset

structure Table (n d L c v : ℕ) (F : ℕ → ℕ → ℕ) : Prop where
  start : ∀ x ≤ L, v ≤ F 0 x
  finish : ∀ x ≤ L, F n x = 0
  omit_step : ∀ i < n, ∀ x < L, d*g i ≤ x →
    F i x ≤ c + F (i+1) (x-d*g i)
  retain : ∀ i < n, ∀ x < L, d*g i ≤ 2*x →
    F i x ≤ x + F (i+1) (min (2*x-d*g i) L)
  large_omit : ∀ i < n, ∀ y ≤ L, L ≤ y + d*g i → F i L ≤ c + F (i+1) y
  large_keep : ∀ i < n, ∀ y ≤ L, 2*L ≤ y + d*g i ∨ y = L →
    F i L ≤ L + F (i+1) y

variable {n d L c v P t : ℕ} {F : ℕ → ℕ → ℕ}
    {A : Finset ℕ} {z : ℤ}

def chargeAt (A : Finset ℕ) (d c : ℕ) (z : ℤ) (i : ℕ) : ℕ :=
  price A d z i + if i ∈ A then c else 0

theorem Table.step (cert : Table n d L c v F) (h : baseline A d t P z)
    {i : ℕ} (hi : i < n) (ht : i < t) :
    F i (min (height A d z i) L) ≤
      chargeAt A d c z i + F (i+1) (min (height A d z (i+1)) L) := by
  have a := gap_step h ht
  by_cases u : height A d z i < L
  · rw [min_eq_left u.le]
    unfold chargeAt price
    unfold price at a
    by_cases e : i ∈ A
    · rw [if_pos e] at a
      have p := cert.omit_step i hi _ u (by omega)
      rw [show height A d z i - d*g i = height A d z (i+1) by omega] at p
      rw [if_pos e,if_pos e,zero_add,min_eq_left (by omega : height A d z (i+1) ≤ L)]
      exact p
    · rw [if_neg e] at a
      have p := cert.retain i hi _ u (by omega)
      rw [show 2*height A d z i - d*g i = height A d z (i+1) by omega] at p
      rw [if_neg e,if_neg e,add_zero]
      exact p
  · rw [min_eq_right (le_of_not_gt u)]
    unfold chargeAt price
    unfold price at a
    by_cases e : i ∈ A
    · rw [if_pos e] at a
      rw [if_pos e,if_pos e,zero_add]
      apply cert.large_omit i hi _ (min_le_right _ _)
      omega
    · rw [if_neg e] at a
      rw [if_neg e,if_neg e,add_zero]
      have s := cert.large_keep i hi _ (min_le_right (height A d z (i+1)) L) (by omega)
      exact s.trans (Nat.add_le_add_right (le_of_not_gt u) _)

theorem Table.prefix (cert : Table n d L c v F) (h : baseline A d t P z)
    (ht : t ≤ n) :
    v ≤ ∑ i ∈ range t, chargeAt A d c z i + F t (min (height A d z t) L) := by
  let V (i : ℕ) := F i (min (height A d z i) L)
  have accum (m : ℕ) (hm : m ≤ t) :
      v ≤ ∑ i ∈ range m, chargeAt A d c z i + V m := by
    induction m with
    | zero =>
      rw [sum_range_zero,zero_add]
      exact cert.start _ (min_le_right _ _)
    | succ i ih =>
      have p : V i ≤ chargeAt A d c z i + V (i+1) := cert.step h (by omega) hm
      have q := ih (by omega)
      rw [sum_range_succ]
      omega
  exact accum t le_rfl

theorem Table.total (cert : Table n d L c v F) (h : baseline A d n P z) :
    v ≤ ∑ i ∈ range n, chargeAt A d c z i := by
  have u := cert.prefix h le_rfl
  rwa [cert.finish _ (min_le_right _ _),add_zero] at u

end Zero251
#print axioms Zero251.Table.step
#print axioms Zero251.Table.prefix
#print axioms Zero251.Table.total
