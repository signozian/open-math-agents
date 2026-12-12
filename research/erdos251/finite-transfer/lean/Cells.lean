import Amplify

/-!
Sliding intervals in a finite portion of an ordered trajectory.
All estimates use the elementary chain identities. No stationarity
or probability distribution is assumed in this file.
-/

noncomputable section
namespace Cell251
open Finset Scales251

structure Data where
  x : ℕ → ℝ
  u : ℕ → ℝ
  size : ℕ
  ok : Chain x u

def row (v : Data) (z L : ℕ) :=
  (range v.size).filter fun i => (z:ℝ) ≤ v.x i ∧ v.x i < (z:ℝ)+L

def high (v : Data) (z L : ℕ) (H : ℝ) :=
  (row v z L).filter fun i => H ≤ v.u i

def bill (v : Data) (z L : ℕ) (H : ℝ) :=
  ∑ i ∈ (row v z L).filter (fun i => v.u i < H), v.u i

def flag (s : Finset ℕ) : ℝ := if s.Nonempty then 1 else 0

def cost (v : Data) (z L : ℕ) (H : ℝ) :=
  flag (row v z L) + 400 * flag (high v z L H)

theorem mem {v : Data} {z L i : ℕ} :
    i ∈ row v z L ↔ i < v.size ∧ (z:ℝ) ≤ v.x i ∧ v.x i < (z:ℝ)+L := by
  rw [row,mem_filter,mem_range]

theorem sub {v : Data} {a b c d : ℕ} (ac : a ≤ c) (bd : c+d ≤ a+b) :
    row v c d ⊆ row v a b := by
  intro i hi
  obtain ⟨le,x,y⟩ := mem.mp hi
  exact mem.mpr ⟨le,le_trans (by exact_mod_cast ac) x,
    y.trans_le (by exact_mod_cast bd)⟩

theorem flag_bounds (s : Finset ℕ) : 0 ≤ flag s ∧ flag s ≤ 1 := by
  unfold flag
  split_ifs <;> norm_num

theorem cost_bounds (v : Data) (z L : ℕ) (H : ℝ) :
    0 ≤ cost v z L H ∧ cost v z L H ≤ 401 := by
  unfold cost
  constructor <;> linarith [flag_bounds (row v z L),flag_bounds (high v z L H)]

theorem charge_pos (v : Data) (z L : ℕ) (H : ℝ) : 0 ≤ bill v z L H :=
  sum_nonneg fun i _ => v.ok.nonnegative i

theorem charge_large (v : Data) (z L i : ℕ) (H : ℝ) (hi : i ∈ row v z L) (low : v.u i < H) :
    v.u i ≤ bill v z L H :=
  single_le_sum (f:=v.u) (fun j _ => v.ok.nonnegative j) (mem_filter.mpr ⟨hi,low⟩)

theorem charge_bound (v : Data) (z L : ℕ) (H : ℝ) (hH : 0 ≤ H) :
    bill v z L H ≤ L + 2*H := by
  let S := (row v z L).filter fun i => v.u i < H
  change (∑ i ∈ S, v.u i) ≤ _
  rcases S.eq_empty_or_nonempty with nil|ne
  · rw [nil,sum_empty]
    positivity
  let a := S.min' ne
  let b := S.max' ne
  have ha : a ∈ S := S.min'_mem _
  have hb : b ∈ S := S.max'_mem _
  have ab : a ≤ b := S.min'_le b hb
  have inc : S ⊆ Ico a (b+1) := by
    intro i hi
    exact mem_Ico.mpr ⟨S.min'_le i hi,Nat.lt_succ_iff.mpr (S.le_max' i hi)⟩
  apply (sum_le_sum_of_subset_of_nonneg inc fun i _ _ => v.ok.nonnegative i).trans
  rw [sum_Ico_succ_top ab,sum_Ico_eq_sum_range,Scales251.total v.ok,Nat.add_sub_of_le ab]
  have first := (mem.mp (mem_filter.mp ha).1).2.1
  have last := (mem.mp (mem_filter.mp hb).1).2.2
  linarith only [first,last,(mem_filter.mp hb).2,v.ok.nonnegative a]

theorem multiplicity (v : Data) (z A L i : ℕ) :
    ((range A).filter (fun a => i ∈ row v (z+a) L)).card ≤ L := by
  let S := (range A).filter (fun a => i ∈ row v (z+a) L)
  change S.card ≤ _
  rcases S.eq_empty_or_nonempty with nil|ne
  · simp [nil]
  let a := S.min' ne
  have left : a ∈ S := S.min'_mem _
  have h := (mem.mp (mem_filter.mp left).2).2.2
  have inc : S ⊆ Ico a (a+L) := by
    intro b hb
    have low := (mem.mp (mem_filter.mp hb).2).2.1
    have eq : z+b < z+a+L := by exact_mod_cast low.trans_lt h
    exact mem_Ico.mpr ⟨S.min'_le b hb,by omega⟩
  exact (card_le_card inc).trans (by rw [Nat.card_Ico]; omega)

theorem slide (v : Data) (z A L : ℕ) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ a ∈ range A, ∑ i ∈ row v (z+a) L, f i) ≤
      L * ∑ i ∈ row v z (A+L), f i := by
  let S := row v z (A+L)
  have extend (a : ℕ) (ha : a ∈ range A) :
      ∑ i ∈ row v (z+a) L, f i = ∑ i ∈ S, if i ∈ row v (z+a) L then f i else 0 := by
    rw [← sum_filter]
    congr 1
    ext i
    rw [mem_filter]
    exact ⟨fun h => ⟨sub (by omega) (by have := mem_range.mp ha; omega) h,h⟩,And.right⟩
  rw [sum_congr rfl extend,sum_comm,Finset.mul_sum]
  apply sum_le_sum
  intro i hi
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast multiplicity v z A L i) (hf i)

theorem bill_slide (v : Data) (z A L : ℕ) (H : ℝ) (h0 : 0 ≤ H)
    (hH : H ≤ A) (hl : L ≤ A) :
    (∑ a ∈ range A, bill v (z+a) L H) ≤ 4*(L:ℝ)*A := by
  have b := slide v z A L (fun i => if v.u i < H then v.u i else 0)
    (fun i => by split_ifs <;> first | exact v.ok.nonnegative i | exact le_rfl)
  simp only [← sum_filter] at b
  apply b.trans
  have q := mul_le_mul_of_nonneg_left (charge_bound v z (A+L) H h0) (Nat.cast_nonneg (α:=ℝ) L)
  unfold bill at q
  rw [Nat.cast_add] at q
  have l : (L:ℝ) ≤ A := by exact_mod_cast hl
  linarith only [q,mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg (α:=ℝ) L),
    mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) L)]

theorem flag_le (s : Finset ℕ) : flag s ≤ s.card := by
  unfold flag
  split_ifs with h
  · exact_mod_cast (show 1 ≤ s.card from card_pos.mpr h)
  · positivity

theorem flag_zero (s : Finset ℕ) (h : ¬s.Nonempty) : flag s = 0 := if_neg h

theorem flag_one (s : Finset ℕ) (h : s.Nonempty) : flag s = 1 := if_pos h

theorem scan (v : Data) (z R l : ℕ) (hr : l ≤ R)
    (test : ℕ → Prop) [DecidablePred test] :
    (∑ j ∈ range R, flag ((row v (z+R+j) l).filter test)) ≤
      l * (((row v (z+R) (2*R)).filter test).card:ℝ) := by
  have b := slide v (z+R) R l (fun i => if test i then 1 else 0)
    (fun i => by split_ifs <;> norm_num)
  simp only [sum_boole] at b
  refine (sum_le_sum (s:=range R) (fun j _ => flag_le ((row v (z+R+j) l).filter test))).trans
    (b.trans ?_)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact_mod_cast card_le_card (filter_subset_filter _ (sub le_rfl (by omega)))

theorem scan_all (v : Data) (z R l : ℕ) (hr : l ≤ R) :
    (∑ j ∈ range R, flag (row v (z+R+j) l)) ≤
      l * ((row v (z+R) (2*R)).card:ℝ) := by
  simpa using scan v z R l hr (fun _ => True)

theorem scan_high (v : Data) (z R l : ℕ) (h : ℝ) (hr : l ≤ R) :
    (∑ j ∈ range R, flag (high v (z+R+j) l h)) ≤
      l * ((high v (z+R) (2*R) h).card:ℝ) :=
  scan v z R l hr (fun i => h ≤ v.u i)

#print axioms Cell251.charge_bound
#print axioms Cell251.multiplicity
#print axioms Cell251.bill_slide
end Cell251
