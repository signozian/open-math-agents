import OpenStrip

/-!
Split by a final-cut test or an unaltered interval. In the lower
range just two odd parts suffice for all masks simultaneously.
-/
noncomputable section
namespace Average251
open Finset Remote251 Erase251 Zero251 Limit251
open Classical

variable {k n i : ℕ} {A E : Finset ℕ} {F : Finset (Finset ℕ)}

def panel (k : ℕ) := 2*k+256

def route (k i : ℕ) (A : Finset ℕ) :=
  if i=k then k ≤ A.card else i<k ∧ A.card<k ∧ fresh A (i*panel k) (panel k)

theorem routes (k : ℕ) (A : Finset ℕ) : ∃ i ∈ range (k+1), route k i A := by
  by_cases h : k ≤ A.card
  · exact ⟨k,mem_range.mpr (by omega),by simp [route,h]⟩
  obtain ⟨i,l,a⟩ := unused_strip A (by unfold panel;omega : 0 < panel k) (lt_of_not_ge h)
  refine ⟨i,mem_range.mpr (by omega),?_⟩
  rw [route,if_neg l.ne]
  exact ⟨l,lt_of_not_ge h,a⟩

theorem few_paid (h : A.card < k) (q : k ≤ 45056) (n : ℕ) :
    (paid n A).card ≤ 172032 := by
  have w := card_le_card (show paid n A ⊆ A from filter_subset _ _)
  omega

theorem route_agree (hn : 2^32 ≤ n) (q : k ≤ 45056)
    (s : A ⊆ range n) (u : E ⊆ range n) (a : first n A ≤ 2^k) (b : first n E ≤ 2^k)
    (x : route k i A) (y : route k i E) : core n A = core n E := by
  unfold route at x y
  by_cases z : i=k
  · rw [if_pos z] at x y
    exact same_core (final_agree s u x y a b)
  rw [if_neg z] at x y
  have r : i*panel k + panel k ≤ 2^32 := by
    rw [← Nat.succ_mul]
    exact (Nat.mul_le_mul (x.1.trans_le q) (show panel k ≤ 90368 by unfold panel;omega)).trans
      (by decide)
  exact same_core (strip_agree (near_fresh hn r (few_paid x.2.1 q n) x.2.2)
    (near_fresh hn r (few_paid y.2.1 q n) y.2.2)
    (by unfold panel;omega : 2*k+77 ≤ panel k) a b)

theorem few_agree (hn : 2^32 ≤ n) (q : k ≤ 16384)
    (a : first n A ≤ 2^k) (b : first n E ≤ 2^k) (x : A.card<k) (y : E.card<k) :
    core n A = core n E := by
  have u : (A ∪ E).card < 2*k := (card_union_le A E).trans_lt (by omega)
  obtain ⟨i,l,d⟩ := unused_strip (A ∪ E) (by unfold panel;omega : 0 < panel k) u
  have r : i*panel k + panel k ≤ 2^32 := by
    rw [← Nat.succ_mul]
    exact (Nat.mul_le_mul (show i+1 ≤ 32768 by omega)
      (show panel k ≤ 33024 by unfold panel;omega)).trans (by decide)
  have v : fresh A (i*panel k) (panel k) :=
    fun j l h w => d j l h (mem_union_left _ w)
  have w : fresh E (i*panel k) (panel k) :=
    fun j l h w => d j l h (mem_union_right _ w)
  exact same_core (strip_agree (near_fresh hn r (few_paid x (by omega) n) v)
    (near_fresh hn r (few_paid y (by omega) n) w)
    (by unfold panel;omega : 2*k+77 ≤ panel k) a b)

theorem two_parts (hn : 2^32 ≤ n) (q : k ≤ 16384)
    (s : A ⊆ range n) (u : E ⊆ range n)
    (a : first n A ≤ 2^k) (b : first n E ≤ 2^k)
    (eq : k ≤ A.card ↔ k ≤ E.card) : core n A = core n E := by
  by_cases v : k ≤ A.card
  · exact same_core (final_agree s u v (eq.mp v) a b)
  exact few_agree hn q a b (by omega) (lt_of_not_ge (mt eq.mpr v))

end Average251
#print axioms Average251.routes
#print axioms Average251.route_agree
#print axioms Average251.few_agree
#print axioms Average251.two_parts
