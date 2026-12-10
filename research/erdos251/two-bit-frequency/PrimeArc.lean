import Remote
import PhaseArc
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.ZMod.Basic

/-! The common two-code arc for the half-gaps of the genuine, zero-indexed primes.
The classical series in Remote has first term 2/2. -/
noncomputable section
namespace PrimeArc
open Remote251

def H (n : ℕ) : ℝ := G n / 2
def halfGap (n : ℕ) : ℕ := g n / 2
def halfWord (n k : ℕ) : ℕ := word n k / 2

/-- All gaps beginning after the prime 2 are even. -/
theorem twice_halfGap {n : ℕ} (hn : 1 ≤ n) : 2*halfGap n = g n := by
  have oddp (j : ℕ) (hj : 1 ≤ j) : Odd (p j) := by
    apply (Nat.prime_nth_prime j).odd_of_ne_two
    have h := Nat.add_two_le_nth_prime j
    omega
  obtain ⟨a,ha⟩ := oddp n hn
  obtain ⟨b,hb⟩ := oddp (n+1) (by omega)
  unfold halfGap g
  omega

theorem twice_halfWord {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : 2*halfWord n k = word n k := by
  cases k with
  | zero => simp [halfWord,word]
  | succ k =>
    have hg := twice_halfGap (n := n+k) (by omega)
    unfold halfWord
    rw [word]
    omega

theorem half_step {n : ℕ} (hn : 1 ≤ n) : H (n+1) = 2*H n - halfGap n := by
  have hg : 2*(halfGap n:ℝ) = g n := by exact_mod_cast twice_halfGap hn
  unfold H
  rw [G_succ]
  linarith

theorem half_identity {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (2:ℝ)^k*H n = (halfWord n k:ℝ) + H (n+k) := by
  have hword : 2*(halfWord n k:ℝ) = word n k := by exact_mod_cast twice_halfWord hn k
  unfold H
  linear_combination (block_identity n k-hword)/2

abbrev samePhase (x y : ℝ) := ∃ z : ℤ, x=y+z

private theorem advance {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (h : samePhase (H i) (H j)) : samePhase (H (i+1)) (H (j+1)) := by
  obtain ⟨z,hz⟩ := h
  refine ⟨2*z-(halfGap i:ℤ)+(halfGap j:ℤ),?_⟩
  rw [half_step hi,half_step hj,hz]
  push_cast
  ring

/-- Every sufficiently late residue class of ranks has a common phase if the
classical series is rational. The period and cutoff are independent of window length. -/
theorem rational_period (hr : ¬ Irrational classicalTotal) :
    ∃ N T : ℕ, 1 ≤ N ∧ 0 < T ∧ ∀ m ≥ N, ∀ k : ℕ, samePhase (H (m+T*k)) (H m) := by
  obtain ⟨r,hr'⟩ := exists_rat_of_not_irrational hr
  let D := 2*r.den
  have hD : 0 < D := Nat.mul_pos (by decide) r.den_pos
  let : NeZero D := ⟨hD.ne'⟩
  have hx : classicalTotal = (r.num:ℝ)/((2:ℝ)^0*r.den) := by rw [hr',Rat.cast_def]; simp
  have repr (i : ℕ) : ∃ z : ℤ, H i = (z:ℝ)/D := by
    obtain ⟨z,hz⟩ := integer_at_rank (m := i) (e := 0) r.num r.den_pos (by omega) hx
    exact ⟨z, by rw [H,hz]; dsimp [D]; push_cast; ring⟩
  choose A hA using repr
  let f (n : ℕ) : ZMod D := A (n+1)
  obtain ⟨i,j,hij,hij'⟩ : ∃ i j : ℕ, i<j ∧ f i=f j := by
    obtain ⟨a,b,hne,heq⟩ := Finite.exists_ne_map_eq_of_infinite f
    rcases lt_or_gt_of_ne hne with hab | hba
    · exact ⟨a,b,hab,heq⟩
    · exact ⟨b,a,hba,heq.symm⟩
  obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ D).mp hij')
  have init : samePhase (H (j+1)) (H (i+1)) := by
    refine ⟨z,?_⟩
    rw [hA,hA]
    have hz' : (A (j+1):ℝ)-A (i+1) = (D:ℝ)*z := by exact_mod_cast hz
    field_simp
    linarith
  have lift (n : ℕ) : samePhase (H (j+1+n)) (H (i+1+n)) := by
    induction n with
    | zero => simpa using init
    | succ n ih => exact advance (i := j+1+n) (j := i+1+n) (by omega) (by omega) ih
  let T := j-i
  have shift (m : ℕ) (hm : i+1 ≤ m) : samePhase (H (m+T)) (H m) := by
    obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le hm
    rw [show m+T=j+1+n by dsimp [T]; omega,hn]
    exact lift n
  refine ⟨i+1,T,by omega,by dsimp [T]; omega,?_⟩
  intro m hm k
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := shift (m+T*k) (by omega)
    refine ⟨a+b,?_⟩
    rw [Nat.mul_succ,←Nat.add_assoc,hb,ha]
    push_cast
    ring

/-- For all starts with this phase, the two codes are fixed by base. -/
theorem prime_two_codes {base : ℝ} {n : ℕ} (hn : 1 ≤ n) (ell : ℕ)
    (phase : samePhase (H n) base) (small : H (n+(ell+2)) ≤ (2:ℝ)^ell) :
    (halfWord n (ell+2):ℤ)/2^ell ≡ ⌊4*base⌋ [ZMOD 4] ∨
    (halfWord n (ell+2):ℤ)/2^ell ≡ ⌊4*base⌋-1 [ZMOD 4] := by
  have ht : 0 ≤ H (n+(ell+2)) := div_nonneg (G_pos _).le (by norm_num)
  have hword : ((halfWord n (ell+2):ℤ):ℝ)+H (n+(ell+2)) =
      (((2^ell:ℕ):ℝ)*4)*H n := by
    push_cast
    rw [←half_identity hn,pow_add]
    norm_num
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using PhaseArc.two_codes
    (s := 2^ell) (by positivity) phase ht (by exact_mod_cast small) hword

/-- The actual prime-series conclusion on a whole late arithmetic progression. -/
theorem rational_prime_arc (hr : ¬ Irrational classicalTotal) :
    ∃ N T : ℕ, 1 ≤ N ∧ 0<T ∧ ∀ m ≥ N, ∀ k ell : ℕ,
      let n := m+T*k
      H (n+(ell+2)) ≤ (2:ℝ)^ell →
        (halfWord n (ell+2):ℤ)/2^ell ≡ ⌊4*H m⌋ [ZMOD 4] ∨
        (halfWord n (ell+2):ℤ)/2^ell ≡ ⌊4*H m⌋-1 [ZMOD 4] := by
  obtain ⟨N,T,hN,hT,h⟩ := rational_period hr
  refine ⟨N,T,hN,hT,?_⟩
  intro m hm k ell
  dsimp only
  intro small
  exact prime_two_codes (by omega) ell (h m hm k) small

/-- The two middle bits of a half-gap word, before reduction modulo four. -/
def code (n ell : ℕ) : ℤ := (halfWord n (ell+2):ℤ)/2^ell

/-- Every candidate late rank period has two small-terminal windows whose
codes are opposite residues modulo four. -/
def OppositeWindows : Prop := ∀ N T : ℕ, 1 ≤ N → 0 < T →
  ∃ m k ell₁ ell₂ : ℕ, N ≤ m ∧
    H (m+(ell₁+2)) ≤ (2:ℝ)^ell₁ ∧
    H ((m+T*k)+(ell₂+2)) ≤ (2:ℝ)^ell₂ ∧
    code (m+T*k) ell₂ ≡ code m ell₁+2 [ZMOD 4]

private theorem not_opposite_in_arc {x y c : ℤ}
    (hx : x ≡ c [ZMOD 4] ∨ x ≡ c-1 [ZMOD 4])
    (hy : y ≡ c [ZMOD 4] ∨ y ≡ c-1 [ZMOD 4]) :
    ¬ y ≡ x+2 [ZMOD 4] := by
  intro h
  simp only [Int.ModEq] at hx hy h
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> omega

/-- This is a sufficient condition on actual consecutive primes for the
irrationality of the classical series. -/
theorem classical_irrational_of_opposite (occurs : OppositeWindows) :
    Irrational classicalTotal := by
  by_contra hr
  obtain ⟨N,T,hN,hT,h⟩ := rational_prime_arc hr
  obtain ⟨m,k,l₁,l₂,hm,h₁,h₂,hop⟩ := occurs N T hN hT
  have hfirst : code m l₁ ≡ ⌊4*H m⌋ [ZMOD 4] ∨ code m l₁ ≡ ⌊4*H m⌋-1 [ZMOD 4] := by
    simpa only [code,Nat.mul_zero,Nat.add_zero] using h m hm 0 l₁ (by simpa using h₁)
  exact (not_opposite_in_arc hfirst (h m hm k l₂ h₂)) hop

/-- The same sufficient condition gives irrationality in the zero-indexed
normalization of the pinned Erdős 251 Lean statement. -/
theorem pinned_irrational_of_opposite (occurs : OppositeWindows) : Irrational total := by
  have h := classical_irrational_of_opposite occurs
  rw [classicalTotal_eq] at h
  exact Irrational.of_div_ratCast (q := (2:ℚ)) (by exact_mod_cast h)

#print axioms PrimeArc.classical_irrational_of_opposite
#print axioms PrimeArc.pinned_irrational_of_opposite
#print axioms PrimeArc.half_identity
#print axioms PrimeArc.rational_period
#print axioms PrimeArc.prime_two_codes
#print axioms PrimeArc.rational_prime_arc
end PrimeArc
