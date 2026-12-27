import WindowAnnulus

/-!
The search space is finite at each n. Only ordinary prime labels
from the two specified windows appear in the arithmetic predicate.
-/
noncomputable section
namespace Collision251
open Remote251 Zero251 Filter Finset

def distance (n i j : ℕ) :=
  (word i (width n)-word j (width n)) % (2:ℤ)^(width n)

def success (n : ℕ) := ∃ i j : ℕ, PairAt n i j ∧ Within n (distance n i j)

theorem reduce {n i j : ℕ} {k : ℤ} (l : 20000 ≤ n)
    (h : Within n (raw i j (width n) k)) :
    distance n i j = raw i j (width n) k := by
  let x := raw i j (width n) k
  obtain ⟨p,q⟩ := h
  have t : 0 < (2:ℤ)^(width n) := by positivity
  have y : (20000:ℤ) ≤ n := by exact_mod_cast l
  have a : 0 < x := by
    apply pos_of_mul_pos_right (lt_of_lt_of_le t p)
    positivity
  have b : x < (2:ℤ)^(width n) := by
    change 2*(n:ℤ)*x ≤ _ at q
    nlinarith
  have s := Int.emod_eq_of_lt a.le b
  unfold x raw at s
  rw [Int.sub_mul_emod_self_left] at s
  exact s

theorem finite_iff {n : ℕ} (l : 20000 ≤ n) : Trigger n ↔ success n := by
  constructor
  · rintro ⟨i,j,g,k,h⟩
    exact ⟨i,j,g,by rwa [reduce l h]⟩
  · rintro ⟨i,j,g,h⟩
    let a := word i (width n)-word j (width n)
    let b := (2:ℤ)^(width n)
    have u : a-b*(a/b)=a%b := by linarith only [Int.emod_add_mul_ediv a b]
    exact ⟨i,j,g,a/b,by change Within n (a-b*(a/b)); rw [u]; exact h⟩

theorem late_hit_bound {n : ℕ} (l : 20000 ≤ n) (yes : success n)
    {q : ℚ} (eq : classicalTotal = (q:ℝ)) : n ≤ 5*q.den := by
  obtain ⟨i,j,_,z,a,b⟩ := certify l ((finite_iff l).mpr yes)
  exact le_of_not_gt (fun u => misses eq u (by linarith only [a] :
    0 < (n:ℝ)*diff classicalTotal i j z) b)

theorem short_test :
    (type_of% @Erdos251.erdos_251) ↔ Cofinal success := by
  change Irrational total ↔ _
  constructor
  · intro h N
    obtain ⟨n,l,ev⟩ := irrational_visits (sufficient (pinned_iff.mp h)) (N+20000)
    have a : 20000 ≤ n := by omega
    exact ⟨n,by omega,(finite_iff a).mp (detect a ev)⟩
  · intro g
    have ir : Irrational classicalTotal := by
      by_contra rat
      obtain ⟨q,eq⟩ := exists_rat_of_not_irrational rat
      obtain ⟨n,l,hit⟩ := g (5*q.den+20000)
      have := late_hit_bound (by omega) hit eq
      omega
    rw [classicalTotal_eq] at ir
    exact Irrational.of_div_ratCast (q := (2:ℚ)) (by exact_mod_cast ir)

end Collision251
#print axioms Collision251.reduce
#print axioms Collision251.finite_iff
#print axioms Collision251.late_hit_bound
#print axioms Collision251.short_test
