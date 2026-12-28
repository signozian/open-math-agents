import ArcRange

/-!
The two tested integer columns produce small even shifts with
a strict vertical margin. Only the integer conditions are needed.
The constant here is four times 338 million.
-/
noncomputable section
namespace Projective251
open Finset Remote251 Erase251 Zero251 Limit251 Average251 Interval251
open Classical

def precise (n : ℕ) (c : Column) : Prop :=
  1352000000*c.q.natAbs ≤ lengthAt n ∧
    1352000000*(remainderOf n c).natAbs < 2^n

def Precision (n : ℕ) : Prop :=
  ∃ c d : Column, independent c d ∧ precise n c ∧ precise n d

def halfLength (n : ℕ) : ℤ := (lengthAt n:ℤ)/2
def allowance23 (n : ℕ) : ℤ := ⌊(lengthAt n:ℝ)/1352000000⌋
def offset (n : ℕ) : ℝ := radius n/676000000
def mesh (n : ℕ) : ℤ := 1352000000*2^n

variable {n : ℕ} {c : Column}

theorem precise.horizontal (s : precise n c) : 1352000000*|(c.q:ℝ)| ≤ lengthAt n := by
  rw [← Int.cast_abs,← Nat.cast_natAbs]
  exact_mod_cast s.1

theorem precise.vertical (s : precise n c) :
    1352000000*|c.gap (refSum n)| < radius n := by
  have a : (1352000000:ℝ)*((remainderOf n c).natAbs:ℝ) < 2^n := by exact_mod_cast s.2
  rw [remainder_eval,show (2:ℝ)^(2*n)=2^n*2^n by rw [← pow_add,two_mul]] at a
  have z := congrArg (fun x : ℝ => (2:ℝ)^n*x) (radial n)
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ 2^n*2^n by positivity)
  linarith only [z,a]

theorem Precision.dense (g : Precision n) : Dense (2*refSum n) (offset n) (allowance23 n) := by
  intro x
  obtain ⟨c,d,p,a,b⟩ := g
  obtain ⟨m,z,h,r,v⟩ := parity_cover p (refSum n) 0 x 0
  rw [sub_zero] at h r
  obtain ⟨j,e⟩ := h
  subst m
  push_cast at r v
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at r
  refine ⟨j,z,?_,?_⟩
  · apply Int.le_floor.mpr
    rw [Int.cast_abs]
    linarith only [r,a.horizontal,b.horizontal]
  · rw [show (j:ℝ)*(2*refSum n)-x-z = 2*j*refSum n-z-x by ring]
    unfold offset
    linarith only [v,a.vertical,b.vertical]

theorem halfLength_eq (p : 0 < n) : 2*(halfLength n:ℝ) = lengthAt n := by
  have e : 2 ∣ lengthAt n := by
    unfold lengthAt
    exact dvd_mul_of_dvd_left (dvd_pow_self _ p.ne') _
  have z : 2 ∣ (lengthAt n:ℤ) := by exact_mod_cast e
  unfold halfLength
  exact_mod_cast Int.mul_ediv_cancel' z

end Projective251
#print axioms Projective251.precise.horizontal
#print axioms Projective251.precise.vertical
#print axioms Projective251.Precision.dense
#print axioms Projective251.halfLength_eq
