import Remote
import Mathlib.Order.Filter.Finite

/-!
Fixed words of consecutive prime gaps followed by large gaps.
The finite-family occurrence input is an explicit hypothesis. This file proves
the extraction and the estimates for the genuine weighted prime-gap tails.
-/
noncomputable section
namespace GapExit
open Filter Remote251

/-- Finite selection from configurations with unbounded exit values.
The starting rank can also be required to exceed any given cutoff. -/
theorem select_word {α : Type*} (family : Finset α) (pattern : ℕ → α) (exit : ℕ → ℕ)
    (h : ∀ B : ℕ, ∃ n, pattern n ∈ family ∧ B ≤ exit n) :
    ∃ w ∈ family, ∀ R B : ℕ, ∃ n ≥ R, pattern n = w ∧ B ≤ exit n := by
  classical
  have hf : ∃ᶠ B : ℕ in atTop, ∃ w ∈ family, ∃ n, pattern n = w ∧ B ≤ exit n := by
    apply Filter.frequently_atTop.mpr
    intro B
    obtain ⟨n,hn,hv⟩ := h B
    exact ⟨B,le_rfl,pattern n,hn,n,rfl,hv⟩
  obtain ⟨w,hw,hrec⟩ := (Filter.frequently_exists_finset family).mp hf
  refine ⟨w,hw,?_⟩
  intro R B
  let C := (Finset.range R).sup exit
  obtain ⟨b,hb,n,hn,hexit⟩ := Filter.frequently_atTop.mp hrec (max B (C+1))
  have hco : C < exit n := by omega
  have hnR : R ≤ n := by
    by_contra! bad
    have hsmall : exit n ≤ C := Finset.le_sup (Finset.mem_range.mpr bad)
    omega
  exact ⟨n,hnR,hn,by omega⟩

/-- The exact ordered word of k ordinary prime gaps, with p(0)=2. -/
def primePattern (k n : ℕ) : Fin k → ℕ := fun i => g (n+i)

/-- The half-gap height of the actual prime series. -/
def height (n : ℕ) : ℝ := G n / 2

/-- The next gap after a word lower bounds every height in the word. -/
theorem height_from_exit (n k i : ℕ) (hi : i ≤ k) :
    (g (n+k):ℝ) < (2:ℝ)^(k-i+2)*height (n+i) := by
  have hrec := G_succ (n+k)
  have hpos := G_pos ((n+k)+1)
  have hfold := block_identity (n+i) (k-i)
  rw [show n+i+(k-i)=n+k by omega] at hfold
  have hw : (0:ℝ) ≤ word (n+i) (k-i) := by positivity
  rw [height,pow_add]
  norm_num
  linarith

/-- Finite selection with a restriction on the allowed starting ranks. -/
theorem recurring_word_on (k : ℕ) (family : Finset (Fin k → ℕ)) (good : ℕ → Prop)
    (h : ∀ B : ℕ, ∃ n, good n ∧ primePattern k n ∈ family ∧ B ≤ g (n+k)) :
    ∃ w ∈ family, ∀ R B : ℕ, ∃ n ≥ R, good n ∧
      primePattern k n = w ∧ B ≤ g (n+k) ∧ ∀ i ≤ k, (B:ℝ) < height (n+i) := by
  classical
  let exit (n : ℕ) := if good n then g (n+k) else 0
  have admissible (B : ℕ) : ∃ n, primePattern k n ∈ family ∧ B ≤ exit n := by
    obtain ⟨n,hg,hn,hB⟩ := h B
    exact ⟨n,hn,by simpa only [exit,if_pos hg] using hB⟩
  obtain ⟨w,hw,hs⟩ := select_word family (primePattern k) exit admissible
  refine ⟨w,hw,?_⟩
  intro R B
  let threshold := max B (2^(k+2)*B)+1
  obtain ⟨n,hn,hnw,he⟩ := hs R threshold
  have hg : good n := by
    by_contra hn'
    rw [show exit n = 0 by simp [exit,hn']] at he
    dsimp [threshold] at he
    omega
  rw [show exit n = g (n+k) by simp [exit,hg]] at he
  have hmax : max B (2^(k+2)*B) ≤ g (n+k) := by dsimp [threshold] at he; omega
  refine ⟨n,hn,hg,hnw,(le_max_left _ _).trans hmax,?_⟩
  intro i hi
  have hB : (2:ℝ)^(k+2)*B ≤ g (n+k) := by
    exact_mod_cast ((le_max_right B (2^(k+2)*B)).trans hmax)
  have hp : (2:ℝ)^(k-i+2) ≤ 2^(k+2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hpB := mul_le_mul_of_nonneg_right hp (show (0:ℝ) ≤ B by positivity)
  exact (mul_lt_mul_iff_right₀ (show (0:ℝ)<2^(k-i+2) by positivity)).mp
    (hpB.trans_lt (hB.trans_lt (height_from_exit n k i hi)))

/-- Rank-level consequence of the bounded-diameter, congruent cluster input.
The input about genuine primes (from the analytic and CRT argument) is stated
explicitly. No quantitative dependence on the requested exit size is needed. -/
theorem from_congruence_clusters (k D q a : ℕ)
    (clusters : ∀ B : ℕ, ∃ n, p (n+k)-p n ≤ D ∧ p n ≡ a [MOD q] ∧
      (∀ i : Fin k, q ∣ g (n+i)) ∧ B ≤ g (n+k)) :
    ∃ w : Fin k → ℕ, (∀ i, w i ≤ D ∧ q ∣ w i) ∧ ∀ R B : ℕ, ∃ n ≥ R,
      p n ≡ a [MOD q] ∧ primePattern k n = w ∧ B ≤ g (n+k) ∧
      ∀ i ≤ k, (B:ℝ) < height (n+i) := by
  classical
  let up (v : Fin k → Fin (D+1)) : Fin k → ℕ := fun i => (v i).val
  let family := Finset.univ.image up
  let good (n : ℕ) : Prop := p n ≡ a [MOD q] ∧ ∀ i : Fin k, q ∣ g (n+i)
  have admits (B : ℕ) : ∃ n, good n ∧ primePattern k n ∈ family ∧ B ≤ g (n+k) := by
    obtain ⟨n,hdiam,hroot,hdiv,hg⟩ := clusters B
    have bound (i : Fin k) : g (n+i) ≤ D := by
      have h₁ : p n ≤ p (n+i) := p_strictMono.monotone (by omega)
      have h₂ : p (n+i+1) ≤ p (n+k) := p_strictMono.monotone (by have := i.isLt; omega)
      unfold g
      omega
    let v (i : Fin k) : Fin (D+1) := ⟨g (n+i), by have := bound i; omega⟩
    exact ⟨n,⟨hroot,hdiv⟩,Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩,hg⟩
  obtain ⟨w,hw,h⟩ := recurring_word_on k family good admits
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hw
  refine ⟨up v,?_,?_⟩
  · obtain ⟨n,_,hn,hnw,_,_⟩ := h 0 0
    intro i
    refine ⟨Nat.le_of_lt_succ (v i).isLt,?_⟩
    rw [←hnw]
    exact hn.2 i
  · intro R B
    obtain ⟨n,hn,hnGood,hnw,hg,hH⟩ := h R B
    exact ⟨n,hn,hnGood.1,hnw,hg,hH⟩

#print axioms GapExit.from_congruence_clusters
#print axioms GapExit.recurring_word_on
#print axioms GapExit.select_word
#print axioms GapExit.height_from_exit
end GapExit
