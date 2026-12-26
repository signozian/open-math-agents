import FiberBound

/-!
Specialize the bound to the integer read by deleting entries from
the first N primes, then evaluating the remaining list by Horner's
rule in base two. The tail of the common continuation is exactly T N.
-/
noncomputable section
namespace Erase251
open Finset Remote251

def closed (A : Finset ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => if i ∈ A then closed A i else 2*closed A i + p i

def kept (A : Finset ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => if i ∈ A then kept A i else kept A i+1

theorem size_eq (A : Finset ℕ) (i : ℕ) :
    kept A i + ((range i) ∩ A).card = i := by
  induction i with
  | zero => simp [kept]
  | succ i ih =>
    have id : (range (i+1) ∩ A) =
        if i ∈ A then insert i (range i ∩ A) else range i ∩ A := by
      ext j
      rw [range_add_one]
      by_cases h : i ∈ A
      · simp only [if_pos h,mem_insert,mem_inter]
        by_cases a : j = i
        · subst j; simp [h]
        · simp [a]
      · simp only [if_neg h,mem_inter,mem_insert]
        by_cases a : j = i
        · subst j; simp [h]
        · simp [a]
    rw [kept,id]
    by_cases h : i ∈ A
    · rw [if_pos h,if_pos h,card_insert_of_notMem (by simp)]
      omega
    · rw [if_neg h,if_neg h]
      omega

theorem kept_eq (A : Finset ℕ) (N : ℕ) (ha : A ⊆ range N) :
    kept A N = N - A.card := by
  have h := size_eq A N
  rw [inter_eq_right.mpr ha] at h
  omega

theorem expand_walk (A : Finset ℕ) (x : ℝ) (i : ℕ) :
    walk A x i = 2^(kept A i) * x - closed A i := by
  induction i with
  | zero => simp [walk,kept,closed]
  | succ i ih =>
    rw [walk,kept,closed]
    by_cases h : i ∈ A
    · simp only [if_pos h,ih]
    · simp only [if_neg h,ih,pow_succ]
      push_cast
      ring

theorem common_walk {A : Finset ℕ} {N m W : ℕ} (ha : A ⊆ range N)
    (hc : A.card = m) (hw : closed A N = W) :
    walk A (((W:ℝ) + T N)/2^(N-m)) N = T N := by
  rw [expand_walk,kept_eq A N ha,hc,hw]
  field_simp
  ring

theorem closed_bound (F : Finset (Finset ℕ)) (W N m b L : ℕ)
    (B : ℝ) (hl : 0 < L) (hb : 0 < B)
    (cost : budget N m b B (T N) ≤ (m:ℝ)*L)
    (inside : ∀ A ∈ F, A ⊆ range N) (count : ∀ A ∈ F, A.card = m)
    (equal : ∀ A ∈ F, closed A N = W) : F.card ≤ (4*L)^m := by
  apply shared_target F (((W:ℝ) + T N)/2^(N-m)) (T N) B N m b L hl hb cost count
  intro A h
  have w := common_walk (inside A h) (count A h) (equal A h)
  exact ⟨inside A h,w.ge,w.le⟩

end Erase251
#print axioms Erase251.size_eq
#print axioms Erase251.expand_walk
#print axioms Erase251.closed_bound
