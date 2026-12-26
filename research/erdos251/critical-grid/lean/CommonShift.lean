import GridIdentity

/-!
Every prefix ending with k retained labels gives its entire family
of terminal masks on one shifted grid. If d times the complete sum
is integral, all these shifts can be taken to be zero.
-/
noncomputable section
namespace Limit251
open Finset Remote251 Erase251 Zero251 Filter
open Classical

variable {n i k d : ℕ} {a : ℤ} {A : Finset ℕ}

theorem at_scale (h : i ≤ 3*k) (l : 4*k ≤ n)
    (cut : 16*d*cap n ≤ 2^k) :
    (d:ℝ)*(T (2*n)*radius (2*n-i)) ≤ radius n/8 := by
  have u := cap_upper n
  have p := radius_anti (show n+k ≤ 2*n-i by omega)
  rw [radius_sum] at p
  have q : (d:ℝ)*cap n*radius k ≤ 1/16 := by
    have b : (16:ℝ)*d*cap n ≤ 2^k := by exact_mod_cast cut
    rw [radius,mul_one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [b]
  have r := mul_le_mul u p (radius_pos _).le (Nat.cast_nonneg (α:=ℝ) _)
  linarith only [mul_le_mul_of_nonneg_left r (Nat.cast_nonneg (α:=ℝ) d),
    mul_le_mul_of_nonneg_right q (radius_pos n).le,radius_pos n]

theorem common_point (s : A ⊆ range i) (e : kept A i = k)
    (h : i ≤ 3*k) (l : 4*k ≤ n) (cut : 16*d*cap n ≤ 2^k) :
    |((d*2^k:ℕ):ℝ)*truncated A (2*n) -
      ((d:ℝ)*closed A i+d*T i)| ≤ radius n/8 := by
  have z := trunc_identity (by omega : i ≤ 2*n) s
  have b := normalized_word A i
  rw [e] at z b
  have g := at_scale h l cut
  have y := mul_nonneg (Nat.cast_nonneg (α:=ℝ) d)
    (mul_nonneg (tail_height (2*n)).1 (radius_pos (2*n-i)).le)
  push_cast
  rw [abs_le]
  constructor <;> linarith only [congrArg (fun t : ℝ => d*t) z,
    congrArg (fun t : ℝ => d*t) b,g,y,radius_pos n]

theorem translation (s : A ⊆ range i) (e : kept A i = k)
    (h : i ≤ 3*k) (l : 4*k ≤ n) (cut : 16*d*cap n ≤ 2^k) :
    A ∈ lattice n (d*2^k) (d*T i) := by
  refine mem_filter.mpr ⟨mem_powerset.mpr (s.trans (range_mono (by omega : i ≤ n))),
    (d:ℤ)*closed A i,?_⟩
  rw [Int.cast_mul,Int.cast_natCast,Int.cast_natCast]
  exact common_point s e h l cut

theorem zero_shift (grid : (d:ℝ)*classicalTotal = a)
    (s : A ⊆ range i) (e : kept A i = k)
    (h : i ≤ 3*k) (l : 4*k ≤ n) (cut : 16*d*cap n ≤ 2^k) :
    A ∈ lattice n (d*2^k) 0 := by
  have v := common_point s e h l cut
  have r : (d:ℝ)*T i = 2^i*(a:ℝ)-d*pre i := by
    rw [T,← classicalTotal_eq,← grid]
    ring
  rw [r] at v
  refine mem_filter.mpr ⟨mem_powerset.mpr (s.trans (range_mono (by omega : i ≤ n))),
    (d:ℤ)*closed A i + ((2:ℤ)^i*a-d*pre i),?_⟩
  push_cast at v ⊢
  rwa [add_zero]

theorem eventual_five (hd : 0 < d) :
    ∀ᶠ k : ℕ in atTop, 0 < k ∧ ∀ j : ℕ, j < 5 → 16*d*cap (4*k+j) ≤ 2^k := by
  filter_upwards [eventual_height (show 0 < d*25 by positivity)] with k s
  refine ⟨s.1,?_⟩
  intro j hj
  apply le_trans _ s.2.1
  have le : 2*(4*k+j)+2 ≤ 5*(2*k+2) := by omega
  have a := Nat.mul_le_mul_left (16*d*100) (Nat.pow_le_pow_left le 2)
  unfold cap
  nlinarith only [a]

end Limit251
#print axioms Limit251.common_point
#print axioms Limit251.translation
#print axioms Limit251.zero_shift
#print axioms Limit251.eventual_five
