import Paired
import Future

/-!
A finite obstruction involving actual primes. Group translated rows
by public pairs of choices, retaining rows with distinct orientations.
A rational sum bounds their number by the size of the terminal lattice.
-/

noncomputable section
namespace Packing251
open Finset Remote251 OneGap251

def loc (n r i : ℕ) : ℤ := (p (n+i):ℤ) - p (n+r)

def Compatible (s : Finset ℕ) (r : ℕ) : Prop :=
  ∀ n ∈ s, ∀ m ∈ s, n ≠ m →
    Paired251.Tree (loc n r) (loc m r) r ∧
    ∃ i, 0 < i ∧ i < r ∧ loc n r i ≠ loc m r i

/-- B bounds each terminal tail by the finite maximum from OneGap251. -/
def Bounded (s : Finset ℕ) (r B : ℕ) : Prop :=
  ∀ n ∈ s, ∀ h < horizon (n+r),
    (h+1)*(h+2)*g (n+r+h) ≤ B*2^(h+1)

theorem tail_bound {s : Finset ℕ} {r B n : ℕ} (bd : Bounded s r B) (hn : n ∈ s) :
    G (n+r) ≤ B := by
  obtain ⟨h,hh,eq⟩ := cap_attained (n+r)
  apply (tail_le _).trans
  rw [eq,charge,div_le_iff₀ (by positivity)]
  exact_mod_cast bd n hn h hh

theorem scaled_pairs {d : ℕ} (odd : Odd d) {x y : ℕ → ℤ} {r : ℕ}
    (pairs : Paired251.Tree x y r) :
    Paired251.Tree (fun i => (d:ℤ)*x i) (fun i => (d:ℤ)*y i) r := by
  intro i hi
  obtain ⟨same,unique⟩ := pairs i hi
  refine ⟨same.mul_left d,?_⟩
  intro suffix eq
  have pos : 0 < d := by have := Nat.odd_iff.mp odd; omega
  have before (j : ℕ) (h : i < j) (u : j < r) : x j = y j :=
    mul_left_cancel₀ (by positivity : (d:ℤ) ≠ 0) (suffix j h u)
  have two := same.dvd
  have four := eq.dvd
  obtain ⟨u,hu⟩ := two
  obtain ⟨a,ha⟩ := odd
  have dcast : (d:ℤ) = 2*a+1 := by exact_mod_cast ha
  have cancel : (4:ℤ) ∣ y i - x i := by
    obtain ⟨v,hv⟩ := four
    refine ⟨v-a*u,?_⟩
    rw [dcast] at hv
    linear_combination hv - 2*(a:ℤ)*hu
  exact congrArg (fun z => (d:ℤ)*z) (unique before (Int.modEq_iff_dvd.mpr cancel))

theorem offset_eq (n r d t : ℕ) :
    (2:ℝ)^t * ((d:ℝ)*(T n - p (n+r))) =
      (Paired251.word (fun i => (d:ℤ)*loc n r i) t:ℝ) +
      (d:ℝ)*(T (n+t) - p (n+r)) := by
  induction t with
  | zero => simp [Paired251.word]
  | succ t ih =>
    rw [pow_succ',mul_assoc,ih,Paired251.word,← Nat.add_assoc n t 1,Packet251.T_succ,loc]
    push_cast
    ring

def state (d n : ℕ) : ℤ := ⌊(d:ℝ)*G n⌋

theorem state_mod {d n : ℕ} (r : ℕ)
    (start : (d:ℝ)*G n=(state d n:ℝ))
    (stop : (d:ℝ)*G (n+r)=(state d (n+r):ℝ)) :
    Paired251.word (fun i => (d:ℤ)*loc n r i) r ≡
      -state d (n+r) [ZMOD 2^r] := by
  let a := state d n + (d:ℤ)*((p n:ℤ)-p (n+r))
  have top : (a:ℝ) = d*(T n-(p (n+r):ℝ)) := by
    unfold a
    push_cast
    rw [← start,G]
    ring
  have id : (2:ℤ)^r*a = Paired251.word (fun i => (d:ℤ)*loc n r i) r + state d (n+r) := by
    apply Int.cast_injective (α:=ℝ)
    push_cast
    rw [top,← stop,G]
    exact offset_eq n r d r
  apply Int.modEq_iff_dvd.mpr
  exact ⟨-a,by linarith only [id]⟩

theorem even_terminal {d N e : ℕ} (he : N+2 ≤ e)
    (integral : ∀ i ≥ N, (d:ℝ)*G i=(state d i:ℝ)) :
    2*(state d e / 2) = state d e := by
  let i := e-1
  have hi : e = i+1 := by unfold i; omega
  have one : 1 ≤ i := by unfold i; omega
  have odd (j : ℕ) (hj : 1 ≤ j) : Odd (p j) := by
    refine (Nat.prime_nth_prime j).odd_of_ne_two ?_
    have := Nat.add_two_le_nth_prime j
    omega
  obtain ⟨a,ha⟩ := odd i one
  obtain ⟨b,hb⟩ := odd (i+1) (by omega)
  have even : (g i:ℤ) = 2*((b:ℤ)-a) := by
    have gt : p i < p (i+1) := p_strictMono (Nat.lt_succ_self i)
    unfold g
    omega
  have id : state d e = 2*state d i-(d:ℤ)*g i := by
    apply Int.cast_injective (α:=ℝ)
    push_cast
    rw [← integral e (by omega),← integral i (by omega),hi, G_succ]
    ring
  have eq : state d e = 2*(state d i-(d:ℤ)*(b-a:ℤ)) := by
    rw [id,even]
    ring
  omega

theorem packing {d r B N : ℕ} (s : Finset ℕ) (hd : 0 < d) (odd : Odd d)
    (integral : ∀ i ≥ N, (d:ℝ)*G i=(state d i:ℝ))
    (late : ∀ n ∈ s, N+2 ≤ n)
    (pairs : Compatible s r) (bd : Bounded s r B) :
    2*s.card ≤ d*B := by
  let f (n : ℕ) := state d (n+r) / 2
  have even (n : ℕ) (hn : n ∈ s) : 2*f n = state d (n+r) :=
    even_terminal (by have := late n hn; omega : N+2 ≤ n+r) integral
  have maps : Set.MapsTo f (↑s) (↑(Icc (1:ℤ) (((d:ℤ)*B)/2))) := by
    intro n hn
    have le := late n hn
    have id : ((2*f n:ℤ):ℝ) = d*G (n+r) := by
      rw [even n hn,← integral (n+r) (by omega)]
    have pos : (0:ℤ) < 2*f n := by
      have : (0:ℝ) < ((2*f n:ℤ):ℝ) := by rw [id]; exact mul_pos (by positivity) (G_pos _)
      exact_mod_cast this
    have up : ((2*f n:ℤ):ℝ) ≤ d*(B:ℝ) := by
      rw [id]
      exact mul_le_mul_of_nonneg_left (tail_bound bd hn) (by positivity)
    have ub : 2*f n ≤ (d:ℤ)*B := by exact_mod_cast up
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have unique : Set.InjOn f (↑s) := by
    intro n hn m hm same
    by_contra diff
    have a := late n hn
    have b := late m hm
    have left := state_mod r (integral n (by omega)) (integral (n+r) (by omega))
    have right := state_mod r (integral m (by omega)) (integral (m+r) (by omega))
    rw [← even n hn,same,even m hm] at left
    obtain ⟨aligned,i,hi,hir,hneq⟩ := pairs n hn m hm diff
    have got : (d:ℤ)*loc n r i=(d:ℤ)*loc m r i :=
      Paired251.extracted _ _ _ (scaled_pairs odd aligned) (left.trans right.symm) i hi hir
    exact hneq (mul_left_cancel₀ (by positivity : (d:ℤ)≠0) got)
  have h := Finset.card_le_card_of_injOn f maps unique
  rw [Int.card_Icc,add_sub_cancel_right] at h
  rw [← Nat.cast_mul] at h
  omega

/-- All the arithmetic in this condition is finite and integral. -/
def ManyRows : Prop :=
  ∀ A N : ℕ, 0 < A → ∃ r B : ℕ, ∃ s : Finset ℕ,
    (∀ n ∈ s, N+2 ≤ n) ∧ Compatible s r ∧ Bounded s r B ∧ A*B < 2*s.card

theorem pinned (hw : ManyRows) : type_of% @Erdos251.erdos_251 := by
  change Irrational total
  by_contra rat
  obtain ⟨x,hx⟩ := exists_rat_of_not_irrational rat
  let y := x/2
  have yr : classicalTotal=(y:ℝ) := by rw [classicalTotal_eq,hx]; simp [y]
  obtain ⟨N,d,odd,den⟩ := Nat.exists_eq_two_pow_mul_odd y.den_nz
  have hd : 0 < d := by have := Nat.odd_iff.mp odd; omega
  have repr : classicalTotal=(y.num:ℝ)/(2^N*(d:ℝ)) := by
    rw [yr,Rat.cast_def,den]
    push_cast
    rfl
  have integral (i : ℕ) (hi : N ≤ i) : (d:ℝ)*G i=(state d i:ℝ) := by
    obtain ⟨z,hz⟩ := integer_at_rank y.num hd hi repr
    rw [state,hz,mul_div_cancel₀ _ (show (d:ℝ)≠0 by positivity),Int.floor_intCast]
  obtain ⟨r,B,s,late,pair,bd,tooMany⟩ := hw d N hd
  exact (not_lt_of_ge (packing s hd odd integral late pair bd)) tooMany

#print axioms Packing251.scaled_pairs
#print axioms Packing251.state_mod
#print axioms Packing251.packing
#print axioms Packing251.pinned
end Packing251
