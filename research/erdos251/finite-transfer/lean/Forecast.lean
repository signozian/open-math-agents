import Pattern

/-!
Past-only countdown at the integer immediately before a test cell.
The residue is fixed before primality inside the cell is observed.
If a long count occurs against this forecast under rationality, the
last height in the cell must be extremely large.
-/

noncomputable section
namespace Cell251
open Finset Remote251
open OMA.R_Erdos251_erdos_251_R3_H1_R1 (integer_cost)

def anchor (X h : ℕ) (j : Fin X) (t : ℕ) := X+1+j.val+t*h

def backward (e k d s : ℕ) := 2^k - (d*(2*word (e-k) k+s))%2^k

def Earlier (v e k : ℕ) : Prop := k ≤ e ∧ p e ≤ v ∧ v < p (e+1)

def Early (v h k d : ℕ) : Prop :=
  ∃ e : ℕ, Earlier v e k ∧ 3*d*h < backward e k d (v-p e)

theorem unique_earlier {v e i k : ℕ} (a : Earlier v e k) (b : Earlier v i k) : e=i := by
  rcases lt_trichotomy e i with h|h|h
  · have u := p_strictMono.monotone (show e+1 ≤ i from h)
    exact False.elim (not_lt_of_ge (u.trans b.2.1) a.2.2)
  · exact h
  · have u := p_strictMono.monotone (show i+1 ≤ e from h)
    exact False.elim (not_lt_of_ge (u.trans a.2.1) b.2.2)

theorem countdown (e k d v : ℕ) (hd : 0 < d) (prev : Earlier v e k)
    (integral : ∀ i, ∃ z : ℤ, (d:ℝ)*G i=z) :
    (backward e k d (v-p e):ℝ) ≤ d*((p (e+1):ℝ)-v+G (e+1)) := by
  have pm : p e ≤ p (e+1) := p_strictMono.monotone (Nat.le_succ e)
  have past := block_identity (e-k) k
  rw [Nat.sub_add_cancel prev.1] at past
  have next := G_succ e
  rw [g,Nat.cast_sub pm] at next
  have eq : ((2^k:ℕ):ℝ) * (2*((d:ℝ)*G (e-k))) -
      d*((p (e+1):ℝ)-v+G (e+1)) = ((d*(2*word (e-k) k+(v-p e)):ℕ):ℝ) := by
    push_cast [Nat.cast_sub prev.2.1]
    linear_combination 2*(d:ℝ)*past - (d:ℝ)*next
  have step : (v:ℝ)<p (e+1) := by exact_mod_cast prev.2.2
  have pos := mul_pos (show (0:ℝ)<d by positivity)
    (add_pos (sub_pos.mpr step) (G_pos (e+1)))
  apply integer_cost (by positivity) pos eq
  obtain ⟨z,hz⟩ := integral (e-k)
  refine ⟨2*z,?_⟩
  rw [hz]
  push_cast
  rfl

/-- At least m+1 consecutive primes occur in the cell, starting at its
first prime. The precomputed distance exceeds three cell lengths. -/
def Against (X h k d N : ℕ) (hp : 0 < h) (j : Fin X) (D t : ℕ) : Prop :=
  Early (anchor X h j t) h k d ∧
  ∃ e m : ℕ, Earlier (anchor X h j t) e k ∧
    e+1 ∈ row (primes X h N hp j) t 1 ∧ e+1+m ∈ row (primes X h N hp j) t 1 ∧
    10*D ≤ 2^m

def challenge (X h k d N : ℕ) (hp : 0 < h) (j : Fin X) (D t : ℕ) : ℝ := by
  classical
  exact if Against X h k d N hp j D t then 1 else 0

theorem signal_forced (X h k d N : ℕ) (hp : 0 < h) (hd : 0 < d)
    (integral : ∀ i, ∃ z : ℤ, (d:ℝ)*G i=z) (j : Fin X) (D t : ℕ) :
    challenge X h k d N hp j D t ≤ flag (high (primes X h N hp j) t 1 (10*D)) := by
  classical
  let v := primes X h N hp j
  unfold challenge
  split_ifs with ok
  · obtain ⟨⟨a,prior,far⟩,e,m,start,first,last,level⟩ := ok
    have same := unique_earlier prior start
    subst a
    have upper := countdown e k d (anchor X h j t) hd start integral
    have small : (p (e+1):ℝ)-anchor X h j t ≤ h := by
      have u := (mem.mp first).2.2
      change ((p (e+1):ℝ)-X-j.val-3/2)/h < (t:ℝ)+((1:ℕ):ℝ) at u
      rw [div_lt_iff₀ (by positivity)] at u
      have bound : p (e+1) < anchor X h j t + h + 1 := by
        have r : (p (e+1):ℝ) < (anchor X h j t:ℝ) + h + 1 := by
          unfold anchor
          push_cast at u ⊢
          linarith only [u]
        exact_mod_cast r
      rw [sub_le_iff_le_add']
      exact_mod_cast Nat.lt_succ_iff.mp bound
    have big : 3*(d:ℝ)*h < d*((p (e+1):ℝ)-anchor X h j t+G (e+1)) :=
      (show 3*(d:ℝ)*h < backward e k d (anchor X h j t - p e) by exact_mod_cast far).trans_le upper
    have now : 2 < v.u (e+1) := by
      change (2:ℝ)<G (e+1)/h
      rw [lt_div_iff₀ (by positivity)]
      apply (mul_lt_mul_iff_right₀ (by positivity : 0 < (d:ℝ))).mp
      linarith only [big,mul_le_mul_of_nonneg_left small (Nat.cast_nonneg (α:=ℝ) d)]
    have l : (t:ℝ) ≤ v.x (e+1) := (mem.mp first).2.1
    have r : v.x (e+1+m) < (t:ℝ)+1 := by simpa using (mem.mp last).2.2
    have low : 1 ≤ v.u (e+1)-(v.x (e+1+m)-v.x (e+1)) := by linarith
    have hit : 10*(D:ℝ) ≤ v.u (e+1+m) := by
      exact (show 10*(D:ℝ) ≤ 2^m by exact_mod_cast level).trans
        ((le_mul_of_one_le_right (by positivity) low).trans (Scales251.amplify v.ok _ _))
    exact (flag_one _ ⟨e+1+m,mem_filter.mpr ⟨last,hit⟩⟩).symm.le
  · exact (flag_bounds _).1

def PastTest : Prop :=
  ∀ d : ℕ, 0 < d → ∃ (X h k N c A : ℕ) (b : Box) (M : ℝ) (hp : 0 < h),
    0 < X ∧ 0 < A ∧ 0 < M ∧ Predictor251.span 0 N c ≤ 10*X ∧
    Schedule (origins X) (challenge X h k d N hp) M 200000 (origins X) b 0 A

theorem pinned (hw : PastTest) : type_of% @Erdos251.erdos_251 := by
  change Irrational total
  by_contra fail
  obtain ⟨x,hx⟩ := exists_rat_of_not_irrational fail
  let y := x/2
  have repr : classicalTotal=(y.num:ℝ)/(2^0*(y.den:ℝ)) := by
    rw [classicalTotal_eq,hx]
    have eq : (x:ℝ)/2=y := by simp [y]
    rw [eq,Rat.cast_def]; simp
  have integral (i : ℕ) : ∃ z : ℤ, (y.den:ℝ)*G i=z := by
    obtain ⟨z,hz⟩ := integer_at_rank y.num y.den_pos (Nat.zero_le i) repr
    refine ⟨z,?_⟩
    rw [hz,mul_div_cancel₀ _ (show (y.den:ℝ) ≠ 0 by exact_mod_cast y.den_nz)]
  obtain ⟨X,h,k,N,c,A,b,M,hp,xp,ap,mp,budget,tests⟩ := hw _ y.den_pos
  have link (j : Fin X) (D t : ℕ) : challenge X h k y.den N hp j D t ≤
      flag (high (primes X h N hp j) t 1 (10*D)) + hit X h N hp ∅ j t :=
    (signal_forced X h k _ N hp y.den_pos integral j D t).trans
      (le_add_of_nonneg_right (flag_bounds _).1)
  have bad := prime_frequency X h N c xp hp ∅ b A ap M mp budget
    (assemble (primes X h N hp) _ link tests)
  rw [card_empty,Nat.cast_zero,mul_zero] at bad
  exact (not_lt_of_ge (Nat.cast_nonneg X)) bad

#print axioms Cell251.countdown
#print axioms Cell251.signal_forced
#print axioms Cell251.pinned
end Cell251
