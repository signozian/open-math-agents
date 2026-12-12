import StableWord
import Future

/-!
A finite fold and the binary expansion of the infinite sum are distinct.
Here we give an explicit condition on the later gaps for a word to
transfer, and a necessary later gap under rationality at the zero word.
-/
noncomputable section
namespace Window251
open Remote251 Response251 WordCore251

theorem remainder_identity (n k : ℕ) :
    ∃ z : ℤ, (2:ℝ)^k*(2^n*classicalTotal-z) =
      (↑(word n k % 2^k):ℝ) + G (n+k) := by
  let m := word n k / 2^k
  refine ⟨(pre n:ℤ)+p n+m,?_⟩
  have v : (word n k:ℝ) = (↑(word n k % 2^k):ℝ) + 2^k*m := by
    exact_mod_cast (Nat.mod_add_div (word n k) (2^k)).symm
  have a := block_identity n k
  unfold G T at a ⊢
  rw [classicalTotal_eq]
  push_cast
  linarith only [a,v]

theorem real_guard (n k r h : ℕ) (g : Guard n k r h) :
    (4*(h:ℝ)+1)*2^k ≤ 2^(r+2)*(↑(word n k % 2^k):ℝ) ∧
    (2:ℝ)^(r+2)*(↑(word n k % 2^k):ℝ) ≤ (4*(h:ℝ)+3)*2^k := by
  unfold Guard at g
  exact_mod_cast g

theorem true_word (n k r h : ℕ) (g : Guard n k r h)
    (exit : (2:ℝ)^(r+2)*OneGap251.cap (n+k) < 2^k) : Inside n r h := by
  obtain ⟨z,hz⟩ := remainder_identity n k
  obtain ⟨lo,hi⟩ := real_guard n k r h g
  have small := (mul_le_mul_of_nonneg_left (OneGap251.tail_le (n+k))
    (show (0:ℝ) ≤ 2^(r+2) by positivity)).trans_lt exit
  have nonneg := mul_nonneg (show (0:ℝ) ≤ 2^(r+2) by positivity) (G_nonneg (n+k))
  have p := show 0 < (2:ℝ)^k by positivity
  have scaled := congrArg (fun u : ℝ => 2^(r+2)*u) hz
  simp only [pow_add (2:ℝ) r 2] at lo hi small nonneg scaled
  refine ⟨z,?_⟩
  constructor
  · apply (mul_lt_mul_iff_right₀ p).mp
    linarith only [lo,nonneg,scaled,p]
  · apply (mul_lt_mul_iff_right₀ p).mp
    linarith only [hi,small,scaled]

theorem exit_lower (n k r d : ℕ) (hd : 0 < d) (budget : 2*d ≤ 2^r)
    (zero : Guard n k r 0) (integral : ∃ z : ℤ, (d:ℝ)*G n = z) :
    (2:ℝ)^k < 2*d*G (n+k) := by
  have small : 2*d*(word n k % 2^k) < 2^k := by
    obtain ⟨_,hi⟩ := zero
    have q := Nat.mul_le_mul_right (word n k % 2^k) budget
    rw [pow_add] at hi
    have p : 0 < 2^k := by positivity
    nlinarith
  have lt : d*(word n k % 2^k) < 2^k := by rw [Nat.mul_assoc] at small; omega
  have mod : (d*word n k) % 2^k = d*(word n k % 2^k) := by
    rw [← Nat.mul_mod_mod,Nat.mod_eq_of_lt lt]
  have low : 2^k < 2*residue n k d := by
    rw [residue,mod]
    rw [Nat.mul_assoc] at small
    omega
  have v := back_upper n k d 1 hd integral
  simp only [back,Nat.cast_one,mul_one,div_one,div_le_iff₀
    (show (0:ℝ) < d by exact_mod_cast hd)] at v
  have t : (2:ℝ)^k < 2*(residue n k d:ℝ) := by exact_mod_cast low
  linarith only [t,v]

def LargeGap (e k d i : ℕ) : Prop :=
  2^k * 2^(i+1) < 2*d*((i+1)*(i+2)*g (e+i))

theorem forced_gap (n k r d : ℕ) (hd : 0 < d) (budget : 2*d ≤ 2^r)
    (zero : Guard n k r 0) (integral : ∃ z : ℤ, (d:ℝ)*G n = z) :
    ∃ i < OneGap251.horizon (n+k), LargeGap (n+k) k d i := by
  have v := (exit_lower n k r d hd budget zero integral).trans_le
    (mul_le_mul_of_nonneg_left (OneGap251.tail_le (n+k)) (by positivity))
  obtain ⟨i,hi,eq⟩ := OneGap251.cap_attained (n+k)
  rw [eq,OneGap251.charge,← mul_div_assoc, lt_div_iff₀ (by positivity)] at v
  exact ⟨i,hi,by unfold LargeGap; exact_mod_cast v⟩

def Quiet : Prop := ∀ d : ℕ, 0 < d → ∃ n k r : ℕ, 2*d ≤ 2^r ∧ Guard n k r 0 ∧
    ∀ i < OneGap251.horizon (n+k), ¬ LargeGap (n+k) k d i

theorem pinned (hw : Quiet) : type_of% @Erdos251.erdos_251 := by
  have irr : Irrational classicalTotal := by
    by_contra rat
    obtain ⟨x,hx⟩ := exists_rat_of_not_irrational rat
    obtain ⟨n,k,r,large,code,quiet⟩ := hw _ x.den_pos
    have repr : classicalTotal = (x.num:ℝ)/(2^0*(x.den:ℝ)) := by
      rw [hx,Rat.cast_def]; simp
    obtain ⟨z,hz⟩ := integer_at_rank (m := n) x.num x.den_pos (Nat.zero_le n) repr
    have h : (x.den:ℝ)*G n = z := by
      rw [hz,mul_div_cancel₀ _ (show (x.den:ℝ)≠0 by exact_mod_cast x.den_nz)]
    obtain ⟨i,hi,bad⟩ := forced_gap n k r x.den x.den_pos large code ⟨z,h⟩
    exact quiet i hi bad
  change Irrational total
  rw [classicalTotal_eq] at irr
  exact Irrational.of_div_ratCast (q := (2:ℚ)) (by exact_mod_cast irr)

end Window251
#print axioms Window251.remainder_identity
#print axioms Window251.true_word
#print axioms Window251.exit_lower
#print axioms Window251.forced_gap
#print axioms Window251.pinned
