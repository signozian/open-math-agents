import InsideBlock

/-!
Every intact input block in the first half of a successful sample
forces a rational with denominator d between two adjacent fractions.
All checks in a certificate are integer inequalities.
-/
namespace Zero251
open Finset Erase251 Remote251

def Strip (r m P D : ℕ) : Prop :=
  ∃ a b c f : ℕ, 0 < b ∧ 0 < f ∧ b*c = a*f+1 ∧
    a*2^m+b < originalBlock r m*b ∧
    (originalBlock r m+P+1)*f < c*2^m ∧ D < b+f

variable {A : Finset ℕ} {n d r m P D : ℕ}

theorem forced_window (h : Hit n d A) (hd : 0 < d) (hP : p (2*n-1) ≤ P)
    (cut : r+m ≤ n) (clean : ∀ i, r ≤ i → i < r+m → i ∉ A) :
    ∃ z : ℤ, ((originalBlock r m:ℝ)-1)/2^m ≤ (z:ℝ)/d ∧
             (z:ℝ)/d ≤ ((originalBlock r m:ℝ)+P+1)/2^m := by
  obtain ⟨z,hz⟩ := scaled_cut h cut
  have one : (1:ℝ) ≤ d := by exact_mod_cast hd
  let x := truncated A (2*n)
  let w := walk A x r
  have l : (2:ℝ)^m*(d*w-z) ≤ 1 := (mul_le_mul_of_nonneg_left
    (le_abs_self _) (by positivity : (0:ℝ) ≤ 2^m)).trans hz
  have t : (2:ℝ)^m*(-(d*w-z)) ≤ 1 := (mul_le_mul_of_nonneg_left
    (neg_le_abs _) (by positivity : (0:ℝ) ≤ 2^m)).trans hz
  obtain ⟨b,c⟩ := cut_bounds (A:=A) (by omega : r+m ≤ 2*n)
  have bound : walk A x (r+m) ≤ P := c.trans (Nat.cast_le.mpr hP)
  have lo : 0 ≤ walk A x (r+m) := b
  rw [block_walk x r m clean] at bound lo
  change 2^m*w - originalBlock r m ≤ (P:ℝ) at bound
  change (0:ℝ) ≤ 2^m*w - originalBlock r m at lo
  have hi := mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (α:=ℝ) d)
  have low := mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) lo
  refine ⟨z,?_,?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [l,one,low]
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [t,one,hi]

theorem strip_excludes (cert : Strip r m P D) (hd : 0 < d) (le : d ≤ D)
    (hP : p (2*n-1) ≤ P) (cut : r+m ≤ n)
    (clean : ∀ i, r ≤ i → i < r+m → i ∉ A) : ¬Hit n d A := by
  intro h
  obtain ⟨z,left,right⟩ := forced_window h hd hP cut clean
  obtain ⟨a,b,c,f,hb,hf,det,lower,upper,big⟩ := cert
  apply (le.trans_lt big).not_ge
  apply Prior.farey_denominator (x := (z:ℝ)/d) hb hf det _ _ z d hd rfl
  · apply lt_of_lt_of_le _ left
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have u : (a:ℝ)*2^m+b < (originalBlock r m:ℝ)*b := by exact_mod_cast lower
    linarith only [u]
  · apply lt_of_le_of_lt right
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast upper

end Zero251
#print axioms Zero251.forced_window
#print axioms Zero251.strip_excludes
