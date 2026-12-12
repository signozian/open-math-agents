import Cells

/-!
The two counting estimates used at both scales. If no height in a
block reaches the exponential threshold, only a few points can be high.
After a sufficiently high first mark even the total count is small.
-/

noncomputable section
namespace Cell251
open Finset Scales251

structure Scale (R l m : ℕ) (h : ℝ) : Prop where
  positive : 0 < R
  fits : l ≤ R
  sparse : 1000000000*l*m ≤ R
  budget : 5*(R:ℝ) ≤ m*h
  height : 0 ≤ h

def Low (v : Data) (z R : ℕ) (Q : ℝ) : Prop :=
  ∀ i ∈ row v z (3*R), v.u i < Q

theorem not_high {v : Data} {z R : ℕ} {Q : ℝ}
    (no : ¬(high v z (3*R) Q).Nonempty) : Low v z R Q := by
  intro i hi
  exact lt_of_not_ge (fun bad => no ⟨i,mem_filter.mpr ⟨hi,bad⟩⟩)

theorem few_all (v : Data) (z R l m : ℕ) (h : ℝ) (s : Scale R l m h)
    (low : Low v z R (2^m)) (trig : (high v z R (10*R)).Nonempty) :
    (row v (z+R) (2*R)).card ≤ m := by
  obtain ⟨i,hi⟩ := trig
  obtain ⟨hi,ui⟩ := mem_filter.mp hi
  have within := mem.mp hi
  let S := row v (z+R) (2*R)
  change S.card ≤ m
  rcases S.eq_empty_or_nonempty with nil|ne
  · simp [nil]
  let b := S.max' ne
  have hb : b ∈ S := S.max'_mem ne
  have order (j : ℕ) (hj : j ∈ S) : i < j := by
    have right := (mem.mp hj).2.1
    rw [Nat.cast_add] at right
    exact lt_of_not_ge (fun rev => by linarith only [v.ok.ordered rev,within.2.2,right])
  have ib := order b hb
  have cover : S ⊆ Ico (i+1) (b+1) := by
    intro j hj
    exact mem_Ico.mpr ⟨order j hj,Nat.lt_succ_iff.mpr (S.le_max' _ hj)⟩
  have count := card_le_card cover
  rw [Nat.card_Ico] at count
  by_contra! failed
  have idx : m ≤ b-i := by omega
  have big := amplify v.ok i (b-i)
  rw [Nat.add_sub_of_le ib.le] at big
  have inside : b ∈ row v z (3*R) := sub (by omega) (by omega) hb
  have span := (mem.mp inside).2.2
  push_cast at span
  have one : (1:ℝ) ≤ R := by exact_mod_cast s.positive
  have reserve : 1 ≤ v.u i - (v.x b - v.x i) := by
    linarith only [span,within.2.1,ui,one]
  have force : (2:ℝ)^m ≤ v.u b := by
    calc
      _ ≤ 2^(b-i) := pow_le_pow_right₀ (by norm_num) idx
      _ ≤ 2^(b-i)*(v.u i-(v.x b-v.x i)) := le_mul_of_one_le_right (by positivity) reserve
      _ ≤ _ := big
  exact not_lt_of_ge force (low _ inside)

theorem few_high (v : Data) (z R l m : ℕ) (h : ℝ) (s : Scale R l m h)
    (low : Low v z R (2^m)) :
    (high v (z+R) (2*R) h).card ≤ 2*m := by
  let S := high v (z+R) (2*R) h
  change S.card ≤ 2*m
  by_contra! failed
  have ne : S.Nonempty := card_pos.mp (by omega)
  let a := S.min' ne
  let b := S.max' ne
  have ha : a ∈ S := S.min'_mem ne
  have hb : b ∈ S := S.max'_mem ne
  have le : a ≤ b := S.min'_le _ hb
  have subset : S ⊆ Icc a b :=
    fun i hi => mem_Icc.mpr ⟨S.min'_le _ hi,S.le_max' _ hi⟩
  have count := card_le_card subset
  rw [Nat.card_Icc] at count
  let k := b-a-m
  have eq : k+m=b-a := by unfold k; omega
  have eq' : a+k+m=b := by omega
  have enough : 2*m ≤ ((range (k+m)).filter (fun j => h ≤ v.u (a+j))).card := by
    have c := card_erase_of_mem hb
    have c' : 2*m ≤ (S.erase b).card := by omega
    refine c'.trans (card_le_card_of_injOn (fun i => i-a) ?_ ?_)
    · intro i hi
      obtain ⟨diff,old⟩ := mem_erase.mp hi
      obtain ⟨lo,up⟩ := mem_Icc.mp (subset old)
      rw [SetLike.mem_coe,mem_filter,mem_range,Nat.add_sub_of_le lo]
      exact ⟨by change i-a < k+m; omega,(mem_filter.mp old).2⟩
    · intro i hi j hj same
      have l := S.min'_le i (mem_erase.mp hi).2
      have r := S.min'_le j (mem_erase.mp hj).2
      change i-a = j-a at same
      change a ≤ i at l
      change a ≤ j at r
      omega
  have forced := many_tall v.ok a k m h s.height enough
  rw [eq'] at forced
  have inside (i : ℕ) (hi : i ∈ S) : i ∈ row v z (3*R) := by
    have r : i ∈ row v (z+R) (2*R) := (mem_filter.mp hi).1
    exact sub (by omega) (by omega) r
  have span := (mem.mp (inside b hb)).2.2
  push_cast at span
  have one : (1:ℝ) ≤ R := by exact_mod_cast s.positive
  have reserve : 1 ≤ m*h - (v.x b - v.x a) := by
    linarith only [span,(mem.mp (inside a ha)).2.1,s.budget,one]
  exact not_lt_of_ge ((le_mul_of_one_le_right (by positivity) reserve).trans forced)
    (low b (inside b hb))

def avg (R : ℕ) (f : ℕ → ℝ) : ℝ := (∑ i ∈ range R,f i)/R
def window (v : Data) (z R l : ℕ) (h : ℝ) :=
  avg R (fun j => cost v (z+R+j) l h)

theorem avg_le {R : ℕ} (hr : 0 < R) {f : ℕ → ℝ} {a : ℝ}
    (h : ∀ i < R, f i ≤ a) : avg R f ≤ a := by
  rw [avg,div_le_iff₀ (by positivity)]
  have out := sum_le_sum (s:=range R) (fun i hi => h i (mem_range.mp hi))
  rw [sum_const,card_range,nsmul_eq_mul,mul_comm (R:ℝ)] at out
  exact out

theorem window_le (v : Data) (z R l : ℕ) (h : ℝ) (hr : 0 < R) :
    window v z R l h ≤ 401 :=
  avg_le hr (fun _i _ => (cost_bounds _ _ _ _).2)

theorem scan_est (v : Data) (z R l m : ℕ) (h : ℝ) (s : Scale R l m h)
    (low : Low v z R (2^m)) (C : ℝ)
    (free : (∑ j ∈ range R,flag (row v (z+R+j) l)) ≤ C*R) :
    window v z R l h ≤ C + (1:ℝ)/1000000 := by
  have rare := (scan_high v z R l h s.fits).trans
    (mul_le_mul_of_nonneg_left (show ((high v (z+R) (2*R) h).card:ℝ) ≤ 2*m by
      exact_mod_cast few_high v z R l m h s low) (by positivity))
  have small : (1000000000:ℝ)*l*m ≤ R := by exact_mod_cast s.sparse
  rw [window,avg,div_le_iff₀ (by exact_mod_cast s.positive : 0 < (R:ℝ))]
  simp only [cost,sum_add_distrib,← Finset.mul_sum]
  linarith only [rare,free,small,Nat.cast_nonneg (α:=ℝ) R]

theorem narrow (v : Data) (z R l m : ℕ) (h : ℝ) (s : Scale R l m h)
    (low : Low v z R (2^m)) : window v z R l h ≤ 1 + (1:ℝ)/1000000 := by
  apply scan_est v z R l m h s low
  simpa using sum_le_sum (s:=range R) (fun i _ => (flag_bounds (row v (z+R+i) l)).2)

theorem sparse (v : Data) (z R l m : ℕ) (h : ℝ) (s : Scale R l m h)
    (low : Low v z R (2^m)) (trig : (high v z R (10*R)).Nonempty) :
    window v z R l h ≤ (1:ℝ)/500000 := by
  have a := (scan_all v z R l s.fits).trans
    (mul_le_mul_of_nonneg_left (show ((row v (z+R) (2*R)).card:ℝ) ≤ m by
      exact_mod_cast few_all v z R l m h s low trig) (by positivity))
  have small : (1000000000:ℝ)*l*m ≤ R := by exact_mod_cast s.sparse
  have r := scan_est v z R l m h s low (1/1000000)
    (by linarith only [a,small,Nat.cast_nonneg (α:=ℝ) R])
  linarith only [r]

#print axioms Cell251.few_all
#print axioms Cell251.few_high
#print axioms Cell251.narrow
#print axioms Cell251.sparse
end Cell251
