import BinaryLimbs

/-!
Integer accumulator behind the two independent prime scans. At
each step the new rounding cost is at most one half of a unit.
-/
noncomputable section
namespace LocalShift251
open Erase251 Remote251 Zero251

def acc : ℕ → ℕ → ℕ
  | _, 0 => 0
  | i, t+1 => (2^64*p i + acc (i+1) t)/2

def err (i t : ℕ) := (2:ℝ)^64*T i-acc i t

theorem rounded (i t : ℕ) :
    0 ≤ 2*err i (t+1)-err (i+1) t ∧ 2*err i (t+1)-err (i+1) t ≤ 1 := by
  let n := 2^64*p i + acc (i+1) t
  have e : 2*err i (t+1)-err (i+1) t=((n%2:ℕ):ℝ) := by
    have h := congrArg (fun x : ℕ => (x:ℝ)) (Nat.mod_add_div n 2)
    unfold err
    rw [orig i,acc]
    rw [show 2^64*p i+acc (i+1) t=n from rfl]
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at h
    have r : (n:ℝ)=2^64*(p i:ℝ)+acc (i+1) t := by unfold n; push_cast; norm_num
    linarith only [h,r]
  rw [e]
  exact ⟨by positivity,by exact_mod_cast Nat.le_of_lt_succ (Nat.mod_lt n (by decide : 0<2))⟩

theorem acc_bound (i t : ℕ) :
    0 ≤ err i t ∧ (2:ℝ)^t*err i t ≤ 2^t+2^64*T (i+t) := by
  induction t generalizing i with
  | zero =>
    have h := (tail_height i).1
    simp only [err,acc,Nat.cast_zero,sub_zero,pow_zero,one_mul,Nat.add_zero]
    constructor <;> linarith
  | succ t ih =>
    obtain ⟨p,q⟩ := ih (i+1)
    obtain ⟨s,y⟩ := rounded i t
    have v := mul_le_mul_of_nonneg_left y (by positivity : (0:ℝ) ≤ 2^t)
    rw [pow_succ,show i+(t+1)=i+1+t by omega]
    constructor <;> linarith

def code64 (i t : ℕ) : ℤ := (acc i t % 2^64:ℕ)

theorem acc_limb {i t : ℕ} (h : 256 ≤ t) (n : i+t+2 ≤ 2^60) :
    Limb (T i) (code64 i t) := by
  have u : ((i+t:ℕ):ℝ)+2 ≤ 2^60 := by exact_mod_cast n
  have mx := (tail_height (i+t)).2.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) u 2) (by positivity))
  have big : (2:ℝ)^256 ≤ 2^t := pow_le_pow_right₀ (by norm_num) h
  obtain ⟨p,q⟩ := acc_bound i t
  have v : err i t ≤ 2 := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<2^t)
    linarith only [q,mx,big]
  refine ⟨(acc i t / 2^64:ℕ),?_⟩
  have eq := congrArg (fun x : ℕ => (x:ℝ)) (Nat.mod_add_div (acc i t) (2^64))
  unfold code64
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Int.cast_natCast] at eq ⊢
  unfold err at p v
  constructor <;> linarith only [p,v,eq]

end LocalShift251
#print axioms LocalShift251.rounded
#print axioms LocalShift251.acc_bound
#print axioms LocalShift251.acc_limb
