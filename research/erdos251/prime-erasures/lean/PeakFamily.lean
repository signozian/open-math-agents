import TargetCount

/-!
One output is necessarily repeated exponentially often. Concentrate
all m omissions on the first 2m labels, then keep every later prime.
-/
namespace Erase251
open Finset Remote251

theorem closed_range (A : Finset ℕ) (N i : ℕ) (hi : i ≤ N) :
    closed A i + p N ≤ 2^(kept A i)*p N := by
  induction i with
  | zero => simp [closed,kept]
  | succ i ih =>
    have hp := p_strictMono.monotone (by omega : i ≤ N)
    have a := ih (by omega)
    rw [closed,kept]
    split
    · exact a
    · rw [pow_succ',mul_assoc]
      omega

theorem peak (m : ℕ) (pos : 0 < m) :
    ∃ W, 2^m ≤ 2*m*p (2*m)*(level (2*m) m W).card := by
  let M := 2^m*p (2*m)
  have pp : 0 < p (2*m) := (Nat.prime_nth_prime (2*m)).pos
  have pm : 0 < M := by unfold M; positivity
  have map : (masks (2*m) m : Set (Finset ℕ)).MapsTo (fun A => closed A (2*m))
        (range M) := by
    intro A ha
    obtain ⟨sub,count⟩ := mem_powersetCard.mp ha
    have v := closed_range A (2*m) (2*m) le_rfl
    rw [kept_eq A (2*m) sub,count,show 2*m-m=m by omega] at v
    exact mem_range.mpr ((Nat.lt_add_of_pos_right pp).trans_le v)
  have size : (2*m).choose m = ∑ W ∈ range M, (level (2*m) m W).card :=
    (masks_size _ _).symm.trans (card_eq_sum_card_fiberwise map)
  obtain ⟨W,_,maxi⟩ := exists_max_image (range M) (fun W => (level (2*m) m W).card)
    (nonempty_range_iff.mpr pm.ne')
  have cap : (2*m).choose m ≤ M*(level (2*m) m W).card := by
    rw [size]
    simpa only [sum_const,card_range,smul_eq_mul] using sum_le_sum maxi
  refine ⟨W,?_⟩
  have a := Nat.four_pow_le_two_mul_self_mul_centralBinom m pos
  rw [Nat.centralBinom_eq_two_mul_choose] at a
  apply le_of_mul_le_mul_left _ (show 0 < 2^m by positivity)
  calc
    2^m*2^m = 4^m := by rw [← mul_pow]; norm_num
    _ ≤ _ := a
    _ ≤ 2*m*(M*(level (2*m) m W).card) := Nat.mul_le_mul_left _ cap
    _ = _ := by unfold M; ring

theorem same_suffix {A C : Finset ℕ} {n : ℕ} (ha : A ⊆ range n)
    (hc : C ⊆ range n) (e : closed A n = closed C n) (N : ℕ) (hn : n ≤ N) :
    closed A N = closed C N := by
  induction N,hn using Nat.le_induction with
  | base => exact e
  | succ i hi ih =>
    have na : i ∉ A := fun h => (mem_range.mp (ha h)).not_ge hi
    have nc : i ∉ C := fun h => (mem_range.mp (hc h)).not_ge hi
    rw [closed,closed,if_neg na,if_neg nc,ih]

theorem large_class (N m : ℕ) (pos : 0 < m) (le : 2*m ≤ N) :
    ∃ W, 2^m ≤ 2*m*p (2*m)*(level N m W).card := by
  obtain ⟨W,lb⟩ := peak m pos
  have ne : (level (2*m) m W).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,card_empty,mul_zero] at lb
    exact (show 0 < 2^m by positivity).not_ge lb
  obtain ⟨C,hc⟩ := ne
  obtain ⟨cm,ec⟩ := mem_filter.mp hc
  have loc := (mem_powersetCard.mp cm).1
  refine ⟨closed C N,lb.trans (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
  intro A ha
  obtain ⟨am,ea⟩ := mem_filter.mp ha
  obtain ⟨sub,num⟩ := mem_powersetCard.mp am
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub.trans (range_subset_range.mpr le),num⟩,
    same_suffix sub loc (ea.trans ec.symm) N le⟩

end Erase251
#print axioms Erase251.peak
#print axioms Erase251.large_class
