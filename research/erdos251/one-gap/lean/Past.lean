import Future

/-!
Select a single width from previously seen gaps. Every sufficiently
late starting rank maps to an endpoint whose width reaches that start
and whose future cap is small on the corresponding scale.
-/

noncomputable section
namespace OneGap251
open Finset Remote251 Response251 Alignment251

/-- The factor from the window-sieve study grows slowly and eventually
absorbs every fixed denominator. -/
def allowance (n : ℕ) := 8*factor n^2*factor (n+1)
def multiplier (e : ℕ) := factor (e/2)

def recent (e r : ℕ) := g (e-1-r)
def limit (e r : ℕ) := (r+2)*(r+3)*recent e 0
def eligible (e r : ℕ) : Prop := ∀ s ∈ range (r+1), 2^s*recent e s ≤ limit e r
def active (e : ℕ) : Finset ℕ := by
  classical
  exact (range e).filter (eligible e)

def height (e : ℕ) := (active e).sup (limit e)
def depth (e : ℕ) := min e (allowance e * height e).log2

theorem allowance_mono : Monotone allowance := by
  intro i j h
  have a := factor_mono h
  have b := factor_mono (Nat.add_le_add_right h 1)
  unfold allowance
  gcongr

theorem allowance_lower (n : ℕ) : 8 ≤ allowance n := by
  have a : 1 ≤ factor n := factor_pos _
  have b : 1 ≤ factor (n+1) := factor_pos _
  exact (show 8 = 8*1^2*1 by decide).le.trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left a 2)) b)

theorem factor_small (n : ℕ) : factor n ≤ n+1 := by
  have s : factor n^2 ≤ n.log2.log2+1 := Boundary251.squared _
  have x := Nat.log2_le_self n
  have y := Nat.log2_le_self n.log2
  exact (show factor n ≤ factor n^2 from Nat.le_self_pow (by decide) _).trans (by omega)

theorem factor_dvd {i j : ℕ} (h : i ≤ j) : factor i ∣ factor j := by
  have le := log_mono (log_mono h)
  apply Nat.factorial_dvd_factorial
  apply Nat.le_findGreatest (P := fun t => t.factorial^2 ≤ j.log2.log2+1)
  · exact (Nat.findGreatest_le (P := fun t => t.factorial^2 ≤ i.log2.log2+1)
      (i.log2.log2+1)).trans (by omega)
  · exact (Boundary251.squared i.log2).trans (by omega)

theorem exponential (k : ℕ) (h : 128 ≤ k) : 65536*k^7 < 2^k := by
  induction k,h using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have est := Nat.pow_le_pow_left (show 16*(k+1) ≤ 17*k by omega) 7
    rw [mul_pow,mul_pow] at est
    rw [pow_succ (2:ℕ)]
    omega

theorem no_late_hit (n k l : ℕ) (hn : 128 ≤ n) (hk : n < k) :
    allowance n * ((k-l+1)*(k-l+2)) * g (n+k-1) < 2^k := by
  have f : factor n ≤ 2*k := (factor_small n).trans (by omega)
  have f' : factor (n+1) ≤ 2*k := (factor_small _).trans (by omega)
  have a : allowance n ≤ 8*(2*k)^2*(2*k) := by unfold allowance; gcongr
  have b : (k-l+1)*(k-l+2) ≤ (2*k)*(2*k) := Nat.mul_le_mul (by omega) (by omega)
  have u : g (n+k-1) ≤ 17*(3*k)^2 := by
    have low : g (n+k-1) ≤ p (n+k) := by
      unfold g
      rw [show n+k-1+1=n+k by omega]
      exact Nat.sub_le _ _
    have hi : p (n+k) ≤ 17*(n+k+2)^2 := by
      exact_mod_cast Prior.nth_prime_le (n+k)
    exact low.trans (hi.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))
  calc
    _ ≤ 8*(2*k)^2*(2*k)*((2*k)*(2*k))*(17*(3*k)^2) := Nat.mul_le_mul (Nat.mul_le_mul a b) u
    _ = 39168*k^7 := by ring
    _ ≤ 65536*k^7 := Nat.mul_le_mul_right _ (by decide)
    _ < 2^k := exponential k (by omega)

theorem plain_last (n : ℕ) (hn : 128 ≤ n) :
    ∃ l : ℕ, 1 ≤ l ∧ l ≤ n ∧ 2^l ≤ allowance n*g (n+l-1) ∧
    ∀ j > l, allowance n*g (n+j-1) < 2^j := by
  let P (j : ℕ) := 2^j ≤ allowance n*g (n+j-1)
  have first : P 1 := by
    have h := Nat.mul_le_mul (allowance_lower n) (show 1 ≤ g (n+1-1) from g_pos _)
    unfold P
    omega
  refine ⟨Nat.findGreatest P n,Nat.le_findGreatest (by omega) first,
    Nat.findGreatest_le _,Nat.findGreatest_spec (by omega) first,?_⟩
  intro j hj
  rcases le_or_gt j n with h|h
  · exact lt_of_not_ge (Nat.findGreatest_is_greatest (P:=P) hj h)
  · have m := no_late_hit n j j hn h
    rw [Nat.sub_self] at m
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by decide : 0 < (0+1)*(0+2)))) m

theorem second_last (n l : ℕ) (hn : 128 ≤ n) (hl : l ≤ n)
    (start : 2^l ≤ allowance n*g (n+l-1)) :
    ∃ k : ℕ, l ≤ k ∧ k ≤ n ∧
      2^k ≤ allowance n*((k-l+1)*(k-l+2))*g (n+k-1) ∧
      ∀ j > k, allowance n*((j-l+1)*(j-l+2))*g (n+j-1) < 2^j := by
  let P (j : ℕ) := 2^j ≤ allowance n*((j-l+1)*(j-l+2))*g (n+j-1)
  have first : P l := by
    unfold P
    rw [Nat.sub_self]
    exact start.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by decide)))
  refine ⟨Nat.findGreatest P n,Nat.le_findGreatest hl first,
    Nat.findGreatest_le _,Nat.findGreatest_spec hl first,?_⟩
  intro j hj
  rcases le_or_gt j n with h|h
  · exact lt_of_not_ge (Nat.findGreatest_is_greatest (P:=P) hj h)
  · exact no_late_hit n j l hn h

theorem recorded (n l k : ℕ) (hl : 1 ≤ l) (hk : l ≤ k)
    (last : ∀ j > l, allowance n*g (n+j-1) < 2^j)
    (hit : 2^k ≤ allowance n*((k-l+1)*(k-l+2))*g (n+k-1)) :
    k ≤ depth (n+k) := by
  let r := k-l-1
  have ep : 0 < n+k := by omega
  have pos : 0 < allowance n := (show 0 < 8 by decide).trans_le (allowance_lower n)
  have pay : 2^k ≤ allowance n * limit (n+k) r := by
    have le : (k-l+1)*(k-l+2) ≤ (r+2)*(r+3) :=
      Nat.mul_le_mul (by unfold r; omega) (by unfold r; omega)
    rw [limit,recent,Nat.sub_zero,← Nat.mul_assoc]
    exact hit.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ le))
  have ok : r ∈ active (n+k) := by
    classical
    rw [active,mem_filter,mem_range]
    refine ⟨by unfold r; omega,?_⟩
    intro s hs
    have he := mem_range.mp hs
    by_cases zero : s = 0
    · subst s
      rw [pow_zero,one_mul,limit]
      exact Nat.le_mul_of_pos_left _ (by positivity)
    have cut : l < k-s := by unfold r at he; omega
    have small := Nat.mul_lt_mul_of_pos_left (last (k-s) cut) (show 0 < 2^s by positivity)
    rw [← pow_add,Nat.add_sub_of_le (by omega : s ≤ k)] at small
    apply (Nat.le_of_mul_le_mul_left _ pos)
    rw [recent,show n+k-1-s = n+(k-s)-1 by omega,mul_left_comm]
    exact small.le.trans pay
  have u : 2^k ≤ allowance (n+k)*height (n+k) :=
    pay.trans (Nat.mul_le_mul (allowance_mono (Nat.le_add_right n k)) (le_sup (f:=limit (n+k)) ok))
  exact le_min (by omega) ((Nat.le_log2 (lt_of_lt_of_le (by positivity) u).ne').mpr u)

theorem covered (n l k : ℕ) (hl : l ≤ k)
    (last : ∀ j > k, allowance n*((j-l+1)*(j-l+2))*g (n+j-1) < 2^j) :
    (allowance n:ℝ) * cap (n+k) ≤ 2^k := by
  obtain ⟨h,_,eq⟩ := cap_attained (n+k)
  rw [eq,charge,← mul_div_assoc,div_le_iff₀ (by positivity)]
  have strict := last (k+(h+1)) (by omega)
  rw [show n+(k+(h+1))-1=n+k+h by omega,pow_add] at strict
  have a : (h+1)*(h+2) ≤ (k+(h+1)-l+1)*(k+(h+1)-l+2) :=
    Nat.mul_le_mul (by omega) (by omega)
  have b : allowance n*((h+1)*(h+2)*g (n+k+h)) ≤ 2^k*2^(h+1) := by
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ a)).trans strict.le
  exact_mod_cast b

/-- Each starting rank has at least one endpoint with a large enough
past window and a small enough bound on every marked future gap. -/
theorem coverage (n : ℕ) (hn : 128 ≤ n) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ k ≤ depth (n+k) ∧
      (allowance n:ℝ)*cap (n+k) ≤ 2^k := by
  obtain ⟨l,hl,hln,first,stopped⟩ := plain_last n hn
  obtain ⟨k,hk,hkn,second,after⟩ := second_last n l hn hln first
  exact ⟨k,hl.trans hk,hkn,recorded n l k hl hk stopped second,covered n l k hk after⟩

#print axioms OneGap251.coverage

#print axioms OneGap251.no_late_hit
#print axioms OneGap251.plain_last
#print axioms OneGap251.second_last
end OneGap251
