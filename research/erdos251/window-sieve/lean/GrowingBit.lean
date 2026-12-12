import Remote

/-!
Moving a nonzero binary residue to the top bit by a run of congruent
consecutive primes. The bounds on the number of such runs are analytical.
-/
namespace Growing251
open Finset Remote251

def fold (c : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 2 * fold c n + c n

theorem small_charge (c : ℕ → ℕ) (n b a : ℕ) (ha : 0 < a)
    (divides : 2^b ∣ 2*fold c n+a) : b < a + ∑ i ∈ range n, c i := by
  induction n generalizing b a with
  | zero =>
    simp only [fold,mul_zero,zero_add] at divides
    simpa using lt_of_lt_of_le Nat.lt_two_pow_self (Nat.le_of_dvd ha divides)
  | succ n ih =>
    rw [fold] at divides
    rw [sum_range_succ]
    cases b with
    | zero => omega
    | succ b =>
      rw [pow_succ'] at divides
      obtain ⟨w,hw⟩ := divides
      rw [mul_assoc] at hw
      have ha2 : 0 < a/2 := by omega
      have low : 2^b ∣ 2*fold c n + (c n + a/2) := ⟨w,by omega⟩
      have prev := ih b (c n+a/2) (by omega) low
      omega

noncomputable def state (e : ℕ) := word 0 e

theorem advance (e : ℕ) : state (e+1) = 2*state e + g e := by
  simp [state,word]

theorem split_state (s k : ℕ) : state (s+k) = 2^k*state s + word s k := by
  induction k with
  | zero => simp [word]
  | succ k ih => rw [← Nat.add_assoc,advance,ih,word,pow_succ]; ring

theorem suffix (e k : ℕ) (he : k ≤ e) : state e ≡ word (e-k) k [MOD 2^k] := by
  have eq := split_state (e-k) k
  rw [Nat.sub_add_cancel he] at eq
  rw [eq]
  exact Nat.ModEq.modulus_mul_add

theorem propagate (s k Q : ℕ) (hg : ∀ i < k, Q ∣ g (s+i)) :
    state (s+k) ≡ 2^k*state s [MOD Q] := by
  induction k with
  | zero => simp [Nat.ModEq]
  | succ k ih =>
    have prev := ih (fun i hi => hg i (by omega))
    rw [← Nat.add_assoc,advance,pow_succ',mul_assoc]
    simpa using (prev.mul_left 2).add (hg k (by omega)).modEq_zero_nat

theorem reset (s k : ℕ) (hg : ∀ i < k, 2^k ∣ g (s+i)) : 2^k ∣ state (s+k) :=
  ((propagate s k _ hg).dvd_iff (dvd_refl _)).mpr (dvd_mul_right _ _)

/-- c records the increases between the ordered residue classes. -/
theorem transition (s n k : ℕ) (c : ℕ → ℕ) (start : 2^k ∣ state s)
    (hg : ∀ i ≤ n, g (s+i) ≡ c i [MOD 2^k]) (last : 0 < c n)
    (cost : (∑ i ∈ range (n+1), c i) ≤ k) :
    ¬ 2^k ∣ state (s+(n+1)) := by
  have eq (m : ℕ) (hm : m ≤ n+1) : state (s+m) ≡ fold c m [MOD 2^k] := by
    induction m with
    | zero => simpa [fold] using start.modEq_zero_nat
    | succ m ih =>
      rw [← Nat.add_assoc,advance,fold]
      exact ((ih (by omega)).mul_left 2).add (hg m (by omega))
  intro div
  have h := ((eq (n+1) le_rfl).dvd_iff (dvd_refl _)).mp div
  rw [fold] at h
  have bad := small_charge c n k (c n) last h
  rw [sum_range_succ] at cost
  omega

theorem top (w b : ℕ) (h : ¬ 2^(b+1) ∣ w) (h2 : 2^(b+1) ∣ 2*w) :
    w ≡ 2^b [MOD 2^(b+1)] := by
  rw [pow_succ'] at h2
  obtain ⟨q,hq⟩ := h2
  rw [mul_assoc] at hq
  have e := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hq
  have odd : ¬ 2 ∣ q := by
    intro he
    apply h
    rw [e,pow_succ]
    exact Nat.mul_dvd_mul_left _ he
  have r : q ≡ 1 [MOD 2] := by unfold Nat.ModEq; omega
  rw [e,pow_succ]
  simpa using r.mul_left' (2^b)

theorem top_bit (r b : ℕ) (hr : b+1 ≤ r) (start : ¬ 2^(b+1) ∣ state r)
    (run : ∀ i < 2*b+2, 2^(b+1) ∣ g (r+i)) :
    ∃ e : ℕ, r ≤ e ∧ e ≤ r+b ∧
      word (e-(b+1)) (b+1) ≡ 2^b [MOD 2^(b+1)] ∧
      word (e+1-(b+1)) (b+1) ≡ 0 [MOD 2^(b+1)] ∧
      ∀ i < b+1, 2^(b+1) ∣ g (e+i) := by
  have ex : ∃ t, 2^(b+1) ∣ state (r+t) := ⟨b+1,reset r (b+1) (fun i hi => run i (by omega))⟩
  let t := Nat.find ex
  have hit : 2^(b+1) ∣ state (r+t) := Nat.find_spec ex
  have upper : t ≤ b+1 := Nat.find_min' ex (reset r (b+1) (fun i hi => run i (by omega)))
  have ht : 0 < t := by
    by_contra! no
    have := Nat.eq_zero_of_le_zero no
    rw [this,Nat.add_zero] at hit
    exact start hit
  let i := t-1
  have prev : ¬ 2^(b+1) ∣ state (r+i) := Nat.find_min ex (show i < t by unfold i; omega)
  have hi : i+1=t := by unfold i; omega
  rw [← hi,← Nat.add_assoc] at hit
  have one := hit
  rw [advance] at one
  have two := (Nat.dvd_add_iff_left (run i (by omega))).mpr one
  have first := (suffix (r+i) (b+1) (by omega)).symm.trans (top _ b prev two)
  have second := (suffix (r+i+1) (b+1) (by omega)).symm.trans hit.modEq_zero_nat
  refine ⟨r+i,by omega,by omega,first,second,?_⟩
  intro j hj
  rw [Nat.add_assoc]
  exact run (i+j) (by omega)

#print axioms Growing251.small_charge
#print axioms Growing251.reset
#print axioms Growing251.transition
#print axioms Growing251.top_bit
end Growing251
