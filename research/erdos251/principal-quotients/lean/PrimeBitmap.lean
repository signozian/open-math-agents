import PeriodicBits

/-!
The sieve uses every step from two through a square-root bound.
The first marked position of a step m is 2m. Zero and one are
covered separately, before taking the complement.
-/
noncomputable section
namespace Principal251
open Finset
open Classical

def stripe (n m : ℕ) := (rep m ((n+m-1)/m)) <<< (2*m)

def cover (n : ℕ) : ℕ → ℕ
  | 0 => 3
  | m+1 => cover n m ||| stripe n (m+2)

def candidates (n s : ℕ) := (2^n-1) ^^^ ((cover n s) % 2^n)

variable {m i s n : ℕ}

theorem stripe_bit (h : 0 < m) (l : i < n) :
    (stripe n m).testBit i = true ↔ 2*m ≤ i ∧ m ∣ i := by
  rw [stripe,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
  have v := Nat.lt_mul_div_succ (n+m-1) h
  rw [Nat.mul_succ] at v
  have k : i-2*m < m*((n+m-1)/m) := by omega
  rw [rep_bit h k]
  exact and_congr_right (fun p => Nat.dvd_sub_iff_left p (dvd_mul_left m 2))

theorem cover_bit (l : i < n) (s : ℕ) : (cover n s).testBit i = true ↔
    i < 2 ∨ ∃ m : ℕ, 2 ≤ m ∧ m ≤ s+1 ∧ 2*m ≤ i ∧ m ∣ i := by
  induction s with
  | zero =>
    simp only [cover,show 3=(2:ℕ)^2-1 by decide,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact ⟨Or.inl,fun r => r.elim id (by rintro ⟨m,a,b,_⟩;omega)⟩
  | succ s ih =>
    rw [cover,Nat.testBit_or,Bool.or_eq_true,ih,stripe_bit (by omega) l]
    constructor
    · rintro ((v|⟨m,a,b,c,d⟩)|⟨u,w⟩)
      · exact Or.inl v
      · exact Or.inr ⟨m,a,by omega,c,d⟩
      · exact Or.inr ⟨s+2,by omega,by omega,u,w⟩
    rintro (r|⟨m,a,b,c,d⟩)
    · exact Or.inl (Or.inl r)
    by_cases e : m=s+2
    · subst m;exact Or.inr ⟨c,d⟩
    exact Or.inl (Or.inr ⟨m,a,by omega,c,d⟩)

theorem small_factor (l : i < n) (u : n ≤ (s+2)^2) :
    ¬ i.Prime ↔ i < 2 ∨ ∃ m : ℕ, 2 ≤ m ∧ m ≤ s+1 ∧ 2*m ≤ i ∧ m ∣ i := by
  constructor
  · intro a
    by_cases p : i < 2
    · exact Or.inl p
    obtain ⟨x,y,b,c,e⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega : 2 ≤ i)).mp a
    have hx : 2 ≤ x := by
      by_contra! w
      have f := Nat.mul_le_mul_right y (show x ≤ 1 by omega)
      omega
    have hy : 2 ≤ y := by
      by_contra! w
      have f := Nat.mul_le_mul_left x (show y ≤ 1 by omega)
      omega
    right
    rw [pow_two] at u
    by_cases r : x ≤ s+1
    · exact ⟨x,hx,r,by rw [← e,mul_comm x];exact Nat.mul_le_mul_right x hy,
        e ▸ dvd_mul_right _ _⟩
    have v : y ≤ s+1 := by
      by_contra! w
      have g := Nat.mul_le_mul (show s+2 ≤ x by omega) (show s+2 ≤ y by omega)
      omega
    exact ⟨y,hy,v,by rw [← e];exact Nat.mul_le_mul_right y hx,e ▸ dvd_mul_left _ _⟩
  rintro (v|⟨m,a,_,b,c⟩) p
  · have := p.two_le;omega
  have w := p.eq_one_or_self_of_dvd m c
  omega

theorem candidate_bit (l : i < n) (u : n ≤ (s+2)^2) :
    (candidates n s).testBit i = true ↔ i.Prime := by
  rw [candidates,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.testBit_mod_two_pow]
  have h := (cover_bit l s).trans (small_factor l u).symm
  simp only [l,decide_true,Bool.true_and]
  cases eq : (cover n s).testBit i <;> simp [eq] at h ⊢ <;> tauto

end Principal251
#print axioms Principal251.stripe_bit
#print axioms Principal251.cover_bit
#print axioms Principal251.small_factor
#print axioms Principal251.candidate_bit
