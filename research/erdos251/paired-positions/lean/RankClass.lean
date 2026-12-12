import Packing

/-!
Grouping rows by a common rank class removes the unknown odd denominator
from the size threshold. The periodicity calculation builds on
period_for_rat from the R3 reduction by signozian.
Source: https://github.com/lefttosolve2/open-math-agents/blob/c9629e0795124f9b80be6239d42bf7e285a05fa2/reductions/Erdos251.erdos_251.R3.lean
-/

noncomputable section
namespace RankClass251
open Finset Remote251 Packing251

def Period (N t : ℕ) : Prop :=
  ∀ n m : ℕ, N ≤ n → N ≤ m → n ≡ m [MOD t] → ∃ z : ℤ, T n - T m = z

theorem periodic (rat : ¬ (type_of% @Erdos251.erdos_251)) :
    ∃ N t : ℕ, 0 < t ∧ Period N t := by
  change ¬Irrational total at rat
  obtain ⟨x,hx⟩ := exists_rat_of_not_irrational rat
  let y := x/2
  have yr : total/2=(y:ℝ) := by rw [hx]; simp [y]
  obtain ⟨N,d,odd,den⟩ := Nat.exists_eq_two_pow_mul_odd y.den_nz
  have dp : 0 < d := by have := Nat.odd_iff.mp odd; omega
  let t := d.totient
  refine ⟨N,t,Nat.totient_pos.mpr dp,?_⟩
  have reduced (j : ℕ) : (2:ℕ)^j ≡ 2^(j%t) [MOD d] := by
    have a : (2:ℕ)^t ≡ 1 [MOD d] := Nat.ModEq.pow_totient odd.coprime_two_left
    have b := (a.pow (j/t)).mul_left (2^(j%t))
    rwa [one_pow,mul_one,← pow_mul,← pow_add,Nat.mod_add_div] at b
  intro n m hn hm eq
  have sub : (n-N)%t = (m-N)%t := Nat.ModEq.sub_right hn hm eq
  have same : (2:ℕ)^(m-N) ≡ 2^(n-N) [MOD d] := by
    have same_n := reduced (n-N)
    rw [sub] at same_n
    exact (reduced (m-N)).trans same_n.symm
  obtain ⟨v,hv⟩ := (Nat.modEq_iff_dvd.mp same)
  refine ⟨v*y.num-pre n+pre m,?_⟩
  have diff : (2:ℝ)^(n-N)-2^(m-N) = d*(v:ℝ) := by exact_mod_cast hv
  have n0 : (2:ℝ)^n = 2^N * 2^(n-N) := by rw [← pow_add,Nat.add_sub_of_le hn]
  have m0 : (2:ℝ)^m = 2^N * 2^(m-N) := by rw [← pow_add,Nat.add_sub_of_le hm]
  rw [T,T,n0,m0,yr,Rat.cast_def,den]
  push_cast
  field_simp
  linear_combination (y.num:ℝ)*diff

theorem separation {N t n m : ℕ} (period : Period N t)
    (hn : N+2 ≤ n) (hm : N+2 ≤ m) (cls : n ≡ m [MOD t]) :
    ∃ z : ℤ, G n - G m = 2*z := by
  have odd (i : ℕ) (hi : 1 ≤ i) : Odd (p i) := by
    refine (Nat.prime_nth_prime i).odd_of_ne_two ?_
    have := Nat.add_two_le_nth_prime i
    omega
  obtain ⟨a,ha⟩ := odd (n-1) (by omega)
  obtain ⟨b,hb⟩ := odd (m-1) (by omega)
  obtain ⟨c,hc⟩ := odd n (by omega)
  obtain ⟨d,hd⟩ := odd m (by omega)
  obtain ⟨z,hz⟩ := period (n-1) (m-1) (by omega) (by omega)
    (Nat.ModEq.sub_right (by omega) (by omega) cls)
  have l := Packet251.T_succ (n-1)
  have r := Packet251.T_succ (m-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at l
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at r
  refine ⟨z-a+b-c+d,?_⟩
  rw [G,G,l,r,ha,hb,hc,hd]
  push_cast
  linarith only [hz]

theorem same_word {N t n m : ℕ} (r : ℕ) (period : Period N t)
    (hn : N ≤ n) (hm : N ≤ m) (cls : n ≡ m [MOD t])
    (same : G (n+r)=G (m+r)) :
    Paired251.word (loc n r) r ≡ Paired251.word (loc m r) r [ZMOD 2^r] := by
  obtain ⟨z,hz⟩ := period n m hn hm cls
  have formula (i : ℕ) :
      (2:ℝ)^r*(T i-p (i+r)) = Paired251.word (loc i r) r + G (i+r) := by
    simpa only [Nat.cast_one,one_mul,G] using offset_eq i r 1 r
  rw [Int.modEq_iff_dvd]
  refine ⟨-z+(p (n+r):ℤ)-p (m+r),?_⟩
  apply Int.cast_injective (α:=ℝ)
  push_cast
  linear_combination formula n - formula m - (2:ℝ)^r*hz + same

theorem bound {N t r B : ℕ} (period : Period N t) (s : Finset ℕ)
    (late : ∀ n ∈ s, N+2 ≤ n)
    (one : ∀ n ∈ s, ∀ m ∈ s, n ≡ m [MOD t])
    (pair : Compatible s r) (bd : Bounded s r (2*B)) :
    s.card ≤ B := by
  let c (n : ℕ) := ⌈G (n+r)/2⌉₊
  have into : Set.MapsTo c (↑s) (↑(Icc 1 B)) := by
    intro n hn
    have up := tail_bound bd hn
    push_cast at up
    exact mem_Icc.mpr ⟨Nat.ceil_pos.mpr (half_pos (G_pos _)),Nat.ceil_le.mpr (by linarith)⟩
  have inj : Set.InjOn c (↑s) := by
    intro n hn m hm same
    by_contra diff
    have a := late n hn
    have b := late m hm
    have cls := one n hn m hm
    obtain ⟨z,hz⟩ := separation period (by omega : N+2 ≤ n+r)
      (by omega : N+2 ≤ m+r) (cls.add_right r)
    have exactG : G (n+r)=G (m+r) := by
      have l (i : ℕ) : G (i+r)/2 ≤ c i := Nat.le_ceil _
      have u (i : ℕ) : (c i:ℝ) < G (i+r)/2 + 1 :=
        Nat.ceil_lt_add_one (half_pos (G_pos _)).le
      have low : -(1:ℝ)<z := by linarith only [hz,l m,u n,congrArg (fun x : ℕ => (x:ℝ)) same]
      have high : (z:ℝ)<1 := by linarith only [hz,l n,u m,congrArg (fun x : ℕ => (x:ℝ)) same]
      have neg : -(1:ℤ)<z := by exact_mod_cast low
      have pos : z<1 := by exact_mod_cast high
      rw [show z = 0 by omega,Int.cast_zero,mul_zero] at hz
      exact sub_eq_zero.mp hz
    obtain ⟨both,i,hi,lt,neq⟩ := pair n hn m hm diff
    exact neq (Paired251.extracted _ _ _ both
      (same_word r period (by omega) (by omega) cls exactG) i hi lt)
  have h := Finset.card_le_card_of_injOn c into inj
  simpa only [Nat.card_Icc,Nat.add_sub_cancel] using h

def Branches : Prop :=
  ∀ N t : ℕ, 0 < t → ∃ r B : ℕ, ∃ s : Finset ℕ,
    (∀ n ∈ s, N+2 ≤ n) ∧ (∀ n ∈ s, ∀ m ∈ s, n ≡ m [MOD t]) ∧
    Compatible s r ∧ Bounded s r (2*B) ∧ B < s.card

theorem pinned (hw : Branches) : type_of% @Erdos251.erdos_251 := by
  by_contra fail
  obtain ⟨N,t,ht,hp⟩ := periodic fail
  obtain ⟨r,B,s,late,one,both,bd,many⟩ := hw N t ht
  exact (not_lt_of_ge (bound hp s late one both bd)) many

#print axioms RankClass251.periodic
#print axioms RankClass251.bound
#print axioms RankClass251.pinned
end RankClass251
