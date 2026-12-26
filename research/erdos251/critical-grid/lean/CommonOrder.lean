import OddCollapse

/-!
At any one order of omission, the odd part of the denominator can
be removed completely, at the cost of choosing a translated grid.
There is no dependence on the size of that odd part.
-/
noncomputable section
namespace Limit251
open Finset Erase251 Remote251 Zero251
open Classical

variable {F : Finset (Finset ℕ)} {n j m d D v : ℕ} {u : ℝ} {A : Finset ℕ}

theorem marked (ha : A ∈ lattice n D u) (hi : m ≤ n) :
    ∃ a : ℤ, |(marker D A m a:ℝ) -
      ((D:ℝ)*walk A (truncated A (2*n)) m - 2^(kept A m)*u)| ≤ 1/8 := by
  obtain ⟨_,a,e⟩ := mem_filter.mp ha
  have len := (kept_small A m).trans hi
  have r := e.trans (div_le_div_of_nonneg_right (radius_anti len) (by norm_num))
  rw [radius,div_right_comm] at r
  have b := (le_div_iff₀ (by positivity)).mp r
  refine ⟨a,?_⟩
  rw [marker,expand_walk]
  push_cast
  rw [abs_sub_comm,show
    (D:ℝ)*(2^(kept A m)*truncated A (2*n)-closed A m)-2^(kept A m)*u -
      (2^(kept A m)*(a:ℝ)-D*closed A m) =
      (D*truncated A (2*n)-(a+u))*2^(kept A m) by ring,
    abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^(kept A m))]
  exact b

theorem one_order (hd : Odd d)
    (inside : F ⊆ lattice n (d*2^v) u) (len : ∀ A ∈ F, kept A n = j) :
    ∃ z : ℝ, F ⊆ lattice n (2^v) z := by
  have sub : ∀ A ∈ F, A ⊆ range n :=
    fun _ h => mem_powerset.mp (mem_filter.mp (inside h)).1
  apply shift_family (z := ((d*2^v:ℕ):ℝ)*walk ∅ (refSum n) n - 2^j*u)
    hd le_rfl sub len
  intro A ha
  obtain ⟨a,e⟩ := marked (inside ha) (le_refl n)
  rw [same_suffix (sub A ha),len A ha] at e
  exact ⟨a,e.trans_lt (by norm_num)⟩

theorem order_budget (hd : Odd d) (h : 1/4 ≤ base (refSum n) n)
    (inside : F ⊆ lattice n (d*2^v) u) (len : ∀ A ∈ F, kept A n = j)
    (b : ℝ) (cost : ∀ A ∈ F, b ≤ expense (refSum n) A) :
    Real.exp (b/5) * (∑ A ∈ F, weight (refSum n) A) ≤
    1+4*((2^v:ℕ):ℝ)*base (refSum n) 0 := by
  obtain ⟨z,t⟩ := one_order hd inside len
  exact cutoff (by positivity) h z b F t cost

end Limit251
#print axioms Limit251.marked
#print axioms Limit251.one_order
#print axioms Limit251.order_budget
