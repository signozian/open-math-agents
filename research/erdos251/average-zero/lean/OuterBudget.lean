import LaterPositions

/-!
Allow an arbitrary power of two in addition to the tested
multiplier. Each deletion spends one block and one extra bit
in the joint budget. Deletions may lie beyond the measured range.
-/
noncomputable section
namespace Average251
open Finset Remote251 Erase251 Zero251 Limit251
open Classical

variable {i v m b : ℕ} {A : Finset ℕ} {x y : ℝ}

theorem free_slot (a : A.card ≤ 261843)
    (l : v+14721*A.card ≤ 14720*262143) :
    ∃ j ∈ strips, fresh A (start j) 14720 ∧ v ≤ kept A (start j) := by
  let L := Ico (262143-A.card) 262144
  have h : ¬L ⊆ A.image (fun i => i/14720) := by
    intro z
    have w := (card_le_card z).trans card_image_le
    unfold L at w
    rw [Nat.card_Ico] at w
    omega
  obtain ⟨j,s,u⟩ := not_subset.mp h
  obtain ⟨p,q⟩ := mem_Ico.mp s
  refine ⟨j,mem_Ico.mpr ⟨by omega,q⟩,?_,?_⟩
  · intro i lo hi r
    have t : j ≤ i/14720 := (Nat.le_div_iff_mul_le (by decide)).mpr lo
    have w : i/14720 < j+1 := (Nat.div_lt_iff_lt_mul (by decide)).mpr
      (by rwa [Nat.succ_mul] : i < (j+1)*14720)
    exact u (mem_image.mpr ⟨i,r,by omega⟩)
  · have z := shifted_rank A (start j)
    unfold start at z ⊢
    omega

theorem clear_before (z : clears (2^v*b) y) (u : v ≤ kept A i) :
    clears b (walk A y i) := by
  obtain ⟨a,e⟩ := z.scale (mul_dvd_mul_right (pow_dvd_pow 2 u) b)
  refine ⟨a-(b:ℤ)*closed A i,?_⟩
  rw [expand_walk]
  push_cast at e ⊢
  linarith only [e]

theorem guard_distance (q : 2^v*b > 0)
    (a : |((2^v*b:ℕ):ℝ)*(x-y)| ≤ radius (2^32))
    (i : ℕ) (l : i ≤ 2^32) (A : Finset ℕ) :
    |walk A y i-walk A x i| ≤ 1 := by
  have p : (1:ℝ) ≤ ((2^v*b:ℕ):ℝ) := by exact_mod_cast q
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at a
  have h := (le_mul_of_one_le_left (abs_nonneg _) p).trans a
  rw [expand_walk,expand_walk,sub_sub_sub_cancel_right,← mul_sub,abs_mul,
    abs_of_pos (by positivity : (0:ℝ) < 2^kept A i),abs_sub_comm,mul_comm]
  exact (le_div_iff₀ (by positivity)).mp (h.trans (radius_anti ((kept_small A i).trans l)))

theorem no_near_marker (g : Measured) (p : 0 < b) (q : b ≤ 2^7296)
    (a : A.card ≤ 261843) (l : v+14721*A.card ≤ 14720*262143)
    (height : ∀ i ≤ 2^32, 0 ≤ walk A x i ∧ walk A x i ≤ (2:ℝ)^74)
    (e : clears (2^v*b) y) :
    radius (2^32) < |((2^v*b:ℕ):ℝ)*(x-y)| := by
  by_contra! z
  obtain ⟨j,hj,f,h⟩ := free_slot a l
  obtain ⟨_,prot,_⟩ := g
  have r : start j+14720 ≤ 2^32 := by have := (ends hj).2;omega
  have w := guard_distance (v:=v) (b:=b) (by positivity) z _ r A
  obtain ⟨u,v'⟩ := abs_le.mp w
  obtain ⟨b₁,b₂⟩ := height _ r
  apply q.not_gt
  apply guard_excludes p (clear_before e h) (prot j hj)
  rw [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat,
    ← block_walk _ _ _ f,abs_le]
  constructor <;> linarith only [u,v',b₁,b₂]

end Average251
#print axioms Average251.free_slot
#print axioms Average251.clear_before
#print axioms Average251.no_near_marker
