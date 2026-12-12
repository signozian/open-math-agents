import WindowCode
import Crossing

/-!
Earlier groups use increasingly large powers of two in their offsets.
At the first prime of a selected group only the previous D prime
positions matter. The remaining shift within the group has length jr.
-/
noncomputable section
namespace Window251
open Remote251

def colour (b r h j : ℕ) := h * 2^(b-(j+1)*r)

def Coloured (y : ℕ → ℕ) (n m b r h a : ℕ) : Prop :=
  ∀ j < m, ∀ t < y j, p (n+before y j+t) ≡ a+colour b r h j [MOD 2^b]

theorem earlier_colour (y : ℕ → ℕ) (n m b r h a j u : ℕ)
    (col : Coloured y n m b r h a) (hj : j < m) (hu : u < before y j) :
    p (n+u) ≡ a [MOD 2^(b-j*r)] := by
  obtain ⟨i,hi,t,ht,eq⟩ := locate y j u hu
  have v := (col i (hi.trans hj) t ht).of_dvd
    (pow_dvd_pow 2 (show b-j*r ≤ b by omega))
  have small : (i+1)*r ≤ j*r := Nat.mul_le_mul_right _ hi
  have dv : 2^(b-j*r) ∣ colour b r h i :=
    dvd_mul_of_dvd_right (pow_dvd_pow 2 (by omega)) _
  rw [eq,← Nat.add_assoc]
  exact v.trans (by simpa using dv.modEq_zero_nat.add_left a)

theorem at_group (y : ℕ → ℕ) (n m b r h a : ℕ)
    (col : Coloured y n m b r h a) (depth : m*r < b) (hh : h < 2^r)
    (hy : ready y m b r) :
    ∃ e, n+b ≤ e ∧ e+r < n+before y m ∧ Exact e b r h ∧
      (∀ i < r, 2^b ∣ g (e+i)) ∧ 2^b ∣ word (e+r-b) b := by
  obtain ⟨j,hj,hpre,hmany⟩ := hy
  let D := b-j*r
  let t := j*r
  let e := n+before y j
  have room : j*r+r < b := by
    rw [← Nat.succ_mul]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hj) depth
  have ht : t+D = b := by unfold D t; omega
  have he : D ≤ e := by unfold D e; omega
  have hd : r < D := by unfold D; omega
  have before_all (i : ℕ) (hi : i < D) : p (e-D+i) ≡ a [MOD 2^D] := by
    have hu : before y j - D + i < before y j := by omega
    rw [show e-D+i=n+(before y j-D+i) by unfold e; omega]
    exact earlier_colour y n m b r h a j _ col hj hu
  have entry0 : p e ≡ a+h*2^(D-r) [MOD 2^D] := by
    have cv : colour b r h j = h*2^(D-r) := by
      unfold colour D
      rw [Nat.succ_mul,Nat.sub_sub]
    rw [← cv]
    exact (col j hj 0 (by omega)).of_dvd (pow_dvd_pow 2 (by omega))
  have inside (i : ℕ) (hi : i < t+r) : 2^(t+D) ∣ g (e+i) := by
    rw [ht]
    rw [Nat.succ_mul] at hmany
    exact internal _ _ (a+colour b r h j) (col j hj i (by unfold t at hi; omega))
      (by rw [Nat.add_assoc]; exact col j hj (i+1) (by unfold t at hi; omega))
  obtain ⟨code,following,last⟩ := place e D t r h a he (by omega) hd.le hh
    before_all entry0 inside
  rw [ht] at code following last
  have endlt : before y (j+1) ≤ before y m :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj) (by intros; omega)
  rw [before_step] at endlt
  rw [Nat.succ_mul] at hmany
  exact ⟨e+t,by unfold e; omega,by unfold e t; omega,code,following,last⟩

theorem fixed_word (y : ℕ → ℕ) (n m b r h a : ℕ)
    (col : Coloured y n m b r h a) (depth : m*r < b) (hh : h < 2^r)
    (many : b+largest y m + m*(m*r) < before y m) :
    ∃ e, n+b ≤ e ∧ e+r < n+before y m ∧ Exact e b r h ∧
      (∀ i < r, 2^b ∣ g (e+i)) ∧ 2^b ∣ word (e+r-b) b :=
  at_group y n m b r h a col depth hh (choose_group y m b r many)

end Window251
#print axioms Window251.earlier_colour
#print axioms Window251.at_group
#print axioms Window251.fixed_word
