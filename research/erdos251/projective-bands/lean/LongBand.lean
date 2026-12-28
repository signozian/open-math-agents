import ExactOrigin

/-!
A test on the actual unedited word with multipliers much larger
than its square-root denominator. An empty band forces a small
rational approximant with a strong residual estimate.
-/
noncomputable section
namespace Projective251
open Finset Remote251 Erase251 Zero251 Limit251 Average251 Interval251
open Classical

def sizeAt (n : ℕ) := p (2*n+6)
def lengthAt (n : ℕ) := 2^n * (sizeAt n)^4
def observed (n : ℕ) := ∃ m ∈ Ico (lengthAt n) (2*lengthAt n), Hit n m ∅

structure Point where
  q : ℕ
  a : ℤ
  pos : 0 < q

def Point.value (c : Point) : ℝ := (c.a:ℝ)/c.q

def Point.tracks (c : Point) (n : ℕ) : Prop :=
  c.q ≤ 16*2^n ∧ (lengthAt n:ℝ)*|(c.q:ℝ)*refSum n-c.a| ≤ 1

variable {n m q : ℕ} {a : ℤ}

theorem size_pos (n : ℕ) : 0 < sizeAt n := (Nat.prime_nth_prime _).pos

theorem length_pos (n : ℕ) : 0 < lengthAt n :=
  Nat.mul_pos (by positivity) (pow_pos (size_pos _) _)

theorem Point.cancel (c : Point) : (c.q:ℝ)*c.value = c.a :=
  mul_div_cancel₀ _ (by exact_mod_cast c.pos.ne')

theorem lift_multiple (h : q ≤ lengthAt n) (p : 0 < q)
    (r : (lengthAt n:ℝ)*|(q:ℝ)*refSum n-a| ≤ 1)
    (z : 16*2^n ≤ q) : observed n := by
  obtain ⟨m,v,j,eq⟩ := period_in_interval p (lengthAt n)
  obtain ⟨l,u⟩ := mem_Ico.mp v
  subst m
  have b : (q:ℝ)*j ≤ 2*lengthAt n := by
    exact_mod_cast (show q*j ≤ 2*lengthAt n by omega)
  have d : (16:ℝ)*2^n ≤ q := by exact_mod_cast z
  have f := (mul_le_mul_of_nonneg_right d (Nat.cast_nonneg (α:=ℝ) j)).trans b
  have w := mul_le_mul_of_nonneg_right f (abs_nonneg ((q:ℝ)*refSum n-a))
  refine ⟨q*j,mem_Ico.mpr ⟨l,by omega⟩,j*a,?_⟩
  change |((q*j:ℕ):ℝ)*refSum n-((j*a:ℤ):ℝ)| ≤ radius n/8
  push_cast
  rw [mul_comm (q:ℝ),mul_assoc,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  have a' : (8:ℝ)*2^n*(j*|(q:ℝ)*refSum n-a|) ≤ 1 := by linarith only [w,r]
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<2^n by positivity)
  rw [← mul_div_assoc,radial]
  linarith only [a']

theorem failure_point (h : ¬observed n) : ∃ c : Point, c.tracks n := by
  obtain ⟨q,p,l,v⟩ := Real.exists_nat_abs_mul_sub_round_le (refSum n) (length_pos n)
  let a := round ((q:ℝ)*refSum n)
  have z : (lengthAt n:ℝ)*|(q:ℝ)*refSum n-a| ≤ 1 := by
    have r : |(q:ℝ)*refSum n-a| ≤ 1/lengthAt n :=
      v.trans (one_div_le_one_div_of_le (by exact_mod_cast length_pos n)
        (le_add_of_nonneg_right (by norm_num)))
    exact (le_div_iff₀' (by exact_mod_cast length_pos n : (0:ℝ)<lengthAt n)).mp r
  exact ⟨⟨q,a,p⟩,(lt_of_not_ge (fun d => h (lift_multiple l p z d))).le,z⟩

end Projective251
#print axioms Projective251.size_pos
#print axioms Projective251.length_pos
#print axioms Projective251.Point.cancel
#print axioms Projective251.lift_multiple
#print axioms Projective251.failure_point
