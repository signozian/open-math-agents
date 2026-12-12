import WordCore

/-!
Prime positions near multiples of powers of two. At relative rank i the
relevant period is 2^(i+1). The integer quotients may have either sign.
The last prime and all later primes must be to the right of the origin.
-/
noncomputable section
namespace Packet251
open Finset Remote251 Hybrid251 WordCore251

theorem T_succ (m : ℕ) : T (m+1) = 2*T m - p m := by
  unfold T
  rw [pre,pow_succ]
  push_cast
  ring

def offset (k : ℕ) (e : ℕ → ℕ) : ℝ := ∑ i ∈ range k, (e i:ℝ)/2^(i+1)

def Aligned (n k h : ℕ) (e : ℕ → ℕ) (q : ℕ → ℤ) : Prop :=
  ∀ i < k, (p (n+i):ℤ) = (h:ℤ)+2^(i+1)*q i+e i

theorem decompose (n k h : ℕ) (e : ℕ → ℕ) (q : ℕ → ℤ)
    (ha : Aligned n k h e q) :
    T n - h = ((∑ i ∈ range k, q i:ℤ):ℝ) + offset k e +
       (T (n+k) - h)/2^k := by
  induction k with
  | zero => simp [offset]
  | succ k ih =>
    have prev := ih (fun i hi => ha i (by omega))
    have step : (p (n+k):ℝ) = (h:ℝ)+2^(k+1)*(q k:ℝ)+e k := by
      exact_mod_cast ha k (Nat.lt_succ_self k)
    rw [sum_range_succ,Int.cast_add,show offset (k+1) e = offset k e + (e k:ℝ)/2^(k+1)
      by rw [offset,offset,sum_range_succ],← Nat.add_assoc n k 1,T_succ]
    rw [prev,step,pow_succ]
    field_simp
    ring

def ceilingCost (n k h t : ℕ) (e b : ℕ → ℕ) : ℝ :=
  offset k e + ((p (n+k):ℝ) - h + charge (n+k) t b)/2^k

/-- All the data here are finite. The exit itself is included in the ceiling. -/
def Certificate (n k h t r c : ℕ) (e b : ℕ → ℕ) (q : ℕ → ℤ) : Prop :=
  Aligned n k h e q ∧ h ≤ p (n+k) ∧ b 0 = 0 ∧ Monotone b ∧
  (c:ℝ) ≤ 2^r * offset k e ∧ (2:ℝ)^r * ceilingCost n k h t e b < (c:ℝ)+1

theorem finite_word (n k h t r c : ℕ) (e b : ℕ → ℕ) (q : ℕ → ℤ)
    (cert : Certificate n k h t r c e b q) : Inside n r c := by
  obtain ⟨ha,hp,h0,mono,lo,hi⟩ := cert
  let z : ℤ := pre n + (h:ℤ) + ∑ i ∈ range k, q i
  have id : (2:ℝ)^n*classicalTotal-(z:ℝ) = offset k e + (T (n+k)-h)/2^k := by
    have eq := decompose n k h e q ha
    rw [classicalTotal_eq]
    unfold z
    rw [Int.cast_add,Int.cast_add,Int.cast_natCast,Int.cast_natCast]
    unfold T at eq ⊢
    linarith only [eq]
  have pos : (0:ℝ)<T (n+k)-h := by
    have gt := G_pos (n+k)
    unfold G at gt
    linarith [show (h:ℝ) ≤ p (n+k) by exact_mod_cast hp]
  have ub : T (n+k)-h ≤ (p (n+k):ℝ)-h+charge (n+k) t b := by
    have top := charge_bound (n+k) t b h0 mono
    unfold G at top
    linarith
  refine ⟨z,?_⟩
  rw [id]
  constructor
  · exact lo.trans_lt (mul_lt_mul_of_pos_left
      (lt_add_of_pos_right _ (by positivity)) (by positivity))
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add_right
      (div_le_div_of_nonneg_right ub (by positivity)) _) (by positivity)) hi

/-- Unbounded precision for the zero code suffices for the pinned conjecture. -/
def Windows : Prop := ∀ M : ℕ, ∃ n k h t r : ℕ, ∃ e b : ℕ → ℕ, ∃ q : ℕ → ℤ,
  M ≤ r ∧ Certificate n k h t r 0 e b q

theorem pinned (hw : Windows) : type_of% @Erdos251.erdos_251 := by
  apply pinned_of_zero
  intro M
  obtain ⟨n,k,h,t,r,e,b,q,large,cert⟩ := hw M
  exact ⟨n,r,large,finite_word n k h t r 0 e b q cert⟩

#print axioms Packet251.decompose
#print axioms Packet251.finite_word
#print axioms Packet251.pinned
end Packet251
