import PointWeight

/-!
For each denominator and each numerator it suffices to beat a
fixed positive threshold once. All nonempty subsets of the first n
labels are used. No unedited prefix of length n is tested.
-/
noncomputable section
namespace Zero251
open Erase251 Remote251 Finset Filter

variable {d n : ℕ} {a : ℤ} {r : ℝ}

theorem first_point (h : (d:ℝ)*classicalTotal = a) (hn : 0 < n)
    (cut : 16*d*cap n ≤ 2^n) :
    ({0} : Finset ℕ) ∈ point n d (2*a-(d:ℤ)*p 0) := by
  have sub : ({0} : Finset ℕ) ⊆ range n := singleton_subset_iff.mpr (mem_range.mpr hn)
  have sub' := sub.trans (range_mono (by omega : n ≤ 2*n))
  refine mem_filter.mpr ⟨mem_powerset.mpr sub,singleton_nonempty _,?_⟩
  have f : front {0} (2*n) = 2*classicalTotal - p 0 :=
    (stable_end sub' (singleton_subset_iff.mpr (mem_range.mpr (by decide : 0 < 1)))).trans
      (first_value (mem_singleton_self _))
  have len : kept {0} (2*n)+1 = 2*n := by rw [kept_eq _ _ sub',card_singleton]; omega
  have b : radius (kept {0} (2*n)) = 2*radius n*radius n := by
    have e := radius_next (kept {0} (2*n))
    rw [len,show radius (2*n)=radius n*radius n by rw [← radius_sum,two_mul]] at e
    linarith only [e]
  obtain ⟨l,u⟩ := stop_cap {0} n
  rw [f,b] at u
  rw [f] at l
  have t : (d:ℝ)*cap n*radius n ≤ 1/16 := by
    have z : (16:ℝ)*d*cap n ≤ 2^n := by exact_mod_cast cut
    rw [radius,mul_one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [z]
  push_cast
  rw [← h]
  rw [abs_le]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right t (radius_pos n).le,
      mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α:=ℝ) d)]
  · linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) l,radius_pos n]

theorem forced_weight (h : (d:ℝ)*classicalTotal = a) (hn : 0 < n)
    (cut : 16*d*cap n ≤ 2^n) (z : 4*cap n ≤ 2^n) (hr : 0 ≤ r) :
    r/2600 ≤ center n d (2*a-(d:ℤ)*p 0) r := by
  have b := sample_height z
  have u : ∀ A ∈ point n d (2*a-(d:ℤ)*p 0), 0 ≤ r^A.card * weight (refSum n) A :=
    fun _ ha => mul_nonneg (pow_nonneg hr _)
      (weight_pos (by linarith only [b] : 0 < base (refSum n) n)
        (mem_powerset.mp (mem_filter.mp ha).1)).le
  apply le_trans _ (single_le_sum u (first_point h hn cut))
  rw [card_singleton,pow_one,div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (first_weight hn z) hr

def Light (r : ℝ) : Prop :=
  ∀ d : ℕ, 0 < d → ∀ a : ℤ, ∃ n : ℕ,
    0 < n ∧ 16*d*cap n ≤ 2^n ∧ 4*cap n ≤ 2^n ∧ center n d a r < r/2600

theorem weighted_iff (hr : 0 < r) (q : r < 1) : Irrational total ↔ Light r := by
  constructor
  · intro hi d hd a
    have h := sufficient (pinned_iff.mp hi)
    obtain ⟨n,⟨l,u,z⟩,e⟩ := ((eventual_height hd).and
      ((center_limit hd h hr.le q a).eventually_lt_const (by positivity : 0 < r/2600))).exists
    exact ⟨n,l,u,z,e⟩
  · intro loss
    apply pinned_iff.mpr
    apply necessary
    by_contra no
    obtain ⟨s,hs⟩ := exists_rat_of_not_irrational no
    have h : (s.den:ℝ)*classicalTotal = (s.num:ℝ) := by
      rw [hs,Rat.cast_def]
      field_simp [show (s.den:ℝ) ≠ 0 by exact_mod_cast s.den_nz]
    obtain ⟨n,hn,cut,z,lt⟩ := loss s.den s.den_pos (2*s.num-(s.den:ℤ)*p 0)
    exact lt.not_ge (forced_weight h hn cut z hr.le)

theorem weight_target (hr : 0 < r) (u : r < 1) (h : Light r) :
    type_of% @Erdos251.erdos_251 := (weighted_iff hr u).mpr h

end Zero251
#print axioms Zero251.first_point
#print axioms Zero251.forced_weight
#print axioms Zero251.weighted_iff
#print axioms Zero251.weight_target
