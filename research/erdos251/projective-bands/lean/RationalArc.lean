import PhaseNet

/-!
A reduced rational approximation generates a complete grid in
each consecutive block. Compute the required offset by Bezout,
rounding only after fixing the initial real phase.
-/
noncomputable section
namespace Projective251
open Finset Remote251 Erase251 Zero251 Limit251 Average251 Interval251
open Classical

variable {n : ℕ} {x : ℝ} {r : ℚ}

theorem residue_choice (r : ℚ) (b : ℤ) :
    ∃ j : ℕ, j < r.den ∧ ∃ v : ℤ, (j:ℤ)*r.num-b=r.den*v := by
  obtain ⟨k,l,e⟩ := r.isCoprime_num_den
  have p : (0:ℤ) < r.den := by exact_mod_cast r.den_pos
  have a := Int.emod_nonneg (b*k) p.ne'
  let y := b*k/(r.den:ℤ)
  have f : b*k % (r.den:ℤ) + r.den*y=b*k := Int.emod_add_mul_ediv _ _
  refine ⟨(b*k%r.den).toNat,(Int.toNat_lt a).mpr (Int.emod_lt_of_pos _ p),
    -(b*l+y*r.num),?_⟩
  rw [Int.toNat_of_nonneg a]
  linear_combination b*e + r.num*f

theorem rational_mesh (r : ℚ) (v : ℝ) :
    ∃ j : ℕ, j < r.den ∧ ∃ z : ℤ, (r.den:ℝ)*|j*(r:ℝ)-z-v| ≤ 1/2 := by
  let b := round ((r.den:ℝ)*v)
  obtain ⟨j,l,z,u⟩ := residue_choice r b
  have a : (j:ℝ)*r.num-b=r.den*(z:ℝ) := by exact_mod_cast u
  have w : (r.den:ℝ)*(r:ℝ) = (r.num:ℝ) := by exact_mod_cast r.den_mul_eq_num
  refine ⟨j,l,z,?_⟩
  rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) r.den),← abs_mul,
    show (r.den:ℝ)*(j*(r:ℝ)-z-v)=(b:ℝ)-r.den*v by
      linarith only [a,congrArg (fun x : ℝ => (j:ℝ)*x) w],abs_sub_comm]
  exact abs_sub_round _

def GridApprox (n : ℕ) (r : ℚ) : Prop :=
  r.den ≤ lengthAt n ∧
  |2*refSum n-(r:ℝ)| ≤ 1/(((lengthAt n:ℝ)+1)*r.den)

theorem approximation (n : ℕ) : ∃ r : ℚ, GridApprox n r := by
  obtain ⟨r,a,b⟩ := Real.exists_rat_abs_sub_le_and_den_le (2*refSum n) (length_pos n)
  exact ⟨r,b,a⟩

theorem GridApprox.reduced (h : GridApprox n r) :
    (lengthAt n:ℝ)*r.den*|2*refSum n-(r:ℝ)| ≤ 1 := by
  have p := r.den_pos
  have l := length_pos n
  apply (le_div_iff₀' (by positivity : (0:ℝ)<(lengthAt n:ℝ)*r.den)).mp
  exact h.2.trans (one_div_le_one_div_of_le (by positivity) (by gcongr;linarith))

theorem GridApprox.tracks (h : GridApprox n r) (y : r.den ≤ 8*2^n) :
    ∃ c : Point, c.tracks n := by
  have w : (r.den:ℝ)*(r:ℝ) = (r.num:ℝ) := by exact_mod_cast r.den_mul_eq_num
  refine ⟨⟨2*r.den,r.num,Nat.mul_pos (by decide) r.den_pos⟩,?_,?_⟩
  · change 2*r.den ≤ 16*2^n
    omega
  change (lengthAt n:ℝ)*|((2*r.den:ℕ):ℝ)*refSum n-r.num| ≤ 1
  push_cast
  rw [← w,show (2:ℝ)*r.den*refSum n-r.den*(r:ℝ)=r.den*(2*refSum n-(r:ℝ)) by ring,
    abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) r.den),← mul_assoc]
  exact h.reduced

end Projective251
#print axioms Projective251.residue_choice
#print axioms Projective251.rational_mesh
#print axioms Projective251.approximation
#print axioms Projective251.GridApprox.reduced
#print axioms Projective251.GridApprox.tracks
