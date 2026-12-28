import SeparatedScales

/-!
If the series has a denominator at most 2^(189t), there is no
exception at all. The gap predicate recovers the exact reduced
denominator up to the length cutoff on every subsequent scale.
-/
noncomputable section
namespace Interval251
open Finset Remote251 Erase251 Zero251 Limit251 Average251
open Classical

def Denominator (d : ℕ) : Prop := 0 < d ∧ clears d classicalTotal ∧
  ∀ b : ℕ, 0 < b → clears b classicalTotal → d ≤ b

variable {t w d b : ℕ} {y : ℝ}

theorem denominator_of_rational (rat : ¬ Irrational classicalTotal) :
    ∃ d, Denominator d := by
  obtain ⟨q,eq⟩ := exists_rat_of_not_irrational rat
  have p := q.den_pos
  have grid : (q.den:ℝ)*classicalTotal = (q.num:ℝ) := by
    rw [eq,Rat.cast_def]
    field_simp [show (q.den:ℝ) ≠ 0 by exact_mod_cast q.den_nz]
  have h : ∃ b : ℕ, 0 < b ∧ clears b classicalTotal := ⟨_,p,q.num,grid⟩
  exact ⟨Nat.find h,(Nat.find_spec h).1,(Nat.find_spec h).2,
    fun _ u a => Nat.find_min' h ⟨u,a⟩⟩

theorem forced_equal (p : 0 < t) (g : Denominator d) (r : d ≤ 2^(189*t))
    (c : ClosePoint classicalTotal t b y) : classicalTotal=y := by
  apply cleared_product g.2.1 c.rat g.1 (Nat.mul_pos (by positivity) c.pos)
  push_cast
  have a : (2:ℝ)*d*2^(251*t) ≤ 2^(441*t) := by
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast r : (d:ℝ) ≤ 2^(189*t))
        (by norm_num : (0:ℝ) ≤ 2)) (by positivity))
    rw [← pow_succ',← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have e := mul_le_mul_of_nonneg_right a
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) b) (abs_nonneg (classicalTotal-y)))
  linarith only [e,c.err]

theorem ordinary_rational (p : 0 < t) (g : Denominator d) (r : d ≤ 2^(189*t)) :
    ¬exceptional t := by
  rintro ⟨_,y,c,e,_⟩
  rw [scaleError,← forced_equal p g r c,sub_self,mul_zero,mul_zero] at e
  linarith only [e,tail_two (2*(251*t))]

theorem forced_period (g : Denominator d) (a : clears b classicalTotal) : d ∣ b := by
  obtain ⟨z,h⟩ := a
  obtain ⟨c,e⟩ := g.2.1
  apply Nat.dvd_of_mod_eq_zero
  by_contra no
  apply (Nat.mod_lt b g.1).not_ge
  apply g.2.2 _ (Nat.pos_of_ne_zero no)
  refine ⟨z-((b/d:ℕ):ℤ)*c,?_⟩
  have v : (b:ℝ) = ↑(b%d)+(d:ℝ)*↑(b/d) := by exact_mod_cast (Nat.mod_add_div b d).symm
  rw [Int.cast_sub,Int.cast_mul,Int.cast_natCast,← h,← e]
  linarith only [congrArg (fun x : ℝ => x*classicalTotal) v]

theorem rational_gap (h : 64 ≤ t) (g : Denominator d) (r : d ≤ 2^(189*t))
    (c : 2*w ≤ 2^(55*t)) : Gap t w ↔ w < d := by
  refine ⟨gap_upper h g.1 g.2.1,?_⟩
  intro s
  obtain ⟨a,u,z⟩ := clean_block h (ordinary_rational (by omega) g r)
  obtain ⟨x,l,b,v⟩ := miss_multiples s a
  have i := u.1
  have j := u.2
  refine ⟨x,by omega,by omega,?_⟩
  intro m e A f q
  obtain ⟨i',j'⟩ := mem_Ico.mp e
  have y : m ∈ Ico a (a+2^(55*t)) := mem_Ico.mpr ⟨by omega,by omega⟩
  rw [z m y A f q] at q
  have k := r.trans (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 189*t ≤ 251*t))
  exact v m e (forced_period g ((empty_exact h (u.member h y) g.2.1 g.1 k).mp q))

end Interval251
#print axioms Interval251.denominator_of_rational
#print axioms Interval251.forced_equal
#print axioms Interval251.ordinary_rational
#print axioms Interval251.forced_period
#print axioms Interval251.rational_gap
