import GateAlgebra

/-!
Order two insertion positions in the same increasing list. The initial
difference of the extended lists has fixed sign. All later coordinate
differences have that sign until the two lists meet.
-/
namespace Info251

def placed (x : ℕ → ℤ) (i : ℕ) (u : ℤ) (k : ℕ) : ℤ :=
  if k < i then x k else if k = i then u else x (k-1)

def Fits (x : ℕ → ℤ) (i : ℕ) (u : ℤ) : Prop :=
  u < x i ∧ ∀ k < i, x k < u

variable {x y : ℕ → ℤ} {i j r : ℕ} {u v : ℤ}

theorem ordered_insert (inc : StrictMono x) (a : Fits x i u) (b : Fits x j v)
    (h : i ≤ j) (same : i = j → u < v) :
    (∀ k < i, placed x i u k = placed x j v k) ∧
    placed x i u i < placed x j v i ∧
    (∀ k, placed x i u k ≤ placed x j v k) := by
  have before (k : ℕ) (l : k < i) : placed x i u k = placed x j v k := by
    simp [placed,l,l.trans_le h]
  have first : placed x i u i < placed x j v i := by
    rcases h.eq_or_lt with e|l
    · simpa [e,placed] using same e
    · simpa [placed,l] using a.1
  refine ⟨before,first,?_⟩
  intro k
  rcases lt_trichotomy k i with l|e|l
  · exact (before k l).le
  · exact e.symm ▸ first.le
  rw [placed,if_neg l.not_gt,if_neg l.ne',placed]
  rcases lt_trichotomy k j with t|e|t
  · rw [if_pos t]
    exact (inc (by omega : k-1 < k)).le
  · rw [if_neg (by omega),if_pos e]
    exact (b.2 _ (by omega)).le
  · simp [t.not_gt,t.ne']

theorem lower_separation (initial : ∀ k < i, x k = y k) (first : x i < y i)
    (ordered : ∀ k, x k ≤ y k) (r : ℕ) :
    (2:ℤ)^r ≤ horner y (i+1+r) - horner x (i+1+r) := by
  induction r with
  | zero =>
    simp only [horner,agree_prefix initial,pow_zero]
    omega
  | succ r ih =>
    rw [← Nat.add_assoc,pow_succ]
    simp only [horner]
    linarith only [ih,ordered (i+1+r)]

end Info251
#print axioms Info251.ordered_insert
#print axioms Info251.lower_separation
