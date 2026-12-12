import FormalConjectures.ErdosProblems.«251»

/-!
Weighted prime tails below a pivot. A group in a single residue class
fixes the integer contribution. Later negative offsets force a lower
bound on the terminal tail of any rational series.
-/
noncomputable section
namespace Nested251
open Finset

def series (p : ℕ → ℕ) (b : ℕ) : ℝ := ∑' i : ℕ, (p i:ℝ)/b^(i+1)

def pre (p : ℕ → ℕ) (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => b * pre p b n + p n

def V (p : ℕ → ℕ) (b h n : ℕ) :=
  (b:ℝ)^n * series p b - pre p b n - (h:ℝ)/(b-1)

def cost (p : ℕ → ℕ) (b h n t : ℕ) : ℝ :=
  ∑ i ∈ range t, ((h:ℝ)-p (n+i))/(b:ℝ)^(i+1)

theorem advance (p : ℕ → ℕ) (b h n : ℕ) (hb : 2 ≤ b) :
    V p b h (n+1) = b * V p b h n + ((h:ℝ)-p n) := by
  have two : (2:ℝ) ≤ b := by exact_mod_cast hb
  have non : (b:ℝ)-1 ≠ 0 := by linarith
  rw [V,V,pre,pow_succ]
  push_cast
  field_simp
  ring

theorem suffix (p : ℕ → ℕ) (b h n t : ℕ) (hb : 2 ≤ b) :
    V p b h n = V p b h (n+t)/(b:ℝ)^t - cost p b h n t := by
  have bp : (0:ℝ) < b := by positivity
  induction t with
  | zero => simp [cost]
  | succ t ih =>
    rw [cost,sum_range_succ,← Nat.add_assoc n t 1,advance _ _ _ _ hb,
      pow_succ,ih]
    unfold cost
    field_simp
    ring

theorem prefix_class (p : ℕ → ℕ) (b h n l : ℕ) (hb : 2 ≤ b)
    (cong : ∀ i < l, p (n+i) ≡ h [MOD b^l]) :
    ∃ z : ℤ, V p b h n = z + V p b h (n+l)/(b:ℝ)^l := by
  have bp : (0:ℝ) < b := by positivity
  have exactZ (i : ℕ) (small : i < l) : ∃ w : ℤ,
      ((h:ℝ)-p (n+i))/(b:ℝ)^(i+1) = w := by
    have hmod := (cong i small).of_dvd (pow_dvd_pow b (show i+1 ≤ l by omega))
    obtain ⟨w,hw⟩ := hmod.dvd
    refine ⟨w,?_⟩
    rw [div_eq_iff (by positivity),mul_comm]
    exact_mod_cast hw
  choose! w hw using exactZ
  refine ⟨-∑ i ∈ range l,w i,?_⟩
  have eq : cost p b h n l = ((∑ i ∈ range l,w i:ℤ):ℝ) := by
    rw [cost,Int.cast_sum]
    exact sum_congr rfl fun i hi => hw i (mem_range.mp hi)
  rw [suffix p b h n l hb,eq,Int.cast_neg]
  ring

theorem terminal (p : ℕ → ℕ) (b h n l t d : ℕ) (hb : 2 ≤ b) (hd : 0 < d)
    (integral : ∃ a : ℤ, (d:ℝ)*series p b = a)
    (cong : ∀ i < l, p (n+i) ≡ h [MOD b^l])
    (small : d*((b:ℝ)-1)*cost p b h (n+l) t < (b:ℝ)^l)
    (positive : 0 ≤ V p b h (n+l+t)) :
    (b:ℝ)^t * cost p b h (n+l) t ≤ V p b h (n+l+t) := by
  obtain ⟨z,hz⟩ := prefix_class p b h n l hb cong
  obtain ⟨a,ha⟩ := integral
  have two : (2:ℝ) ≤ b := by exact_mod_cast hb
  have non : (0:ℝ) < b-1 := by linarith
  have bp : (0:ℝ) < b := by positivity
  let m : ℤ := ((b:ℤ)-1)*((d:ℤ)*(z+pre p b n)-b^n*a)+d*h
  have identity : (m:ℝ) = d*((b:ℝ)-1)*(z-V p b h n) := by
    unfold m V
    push_cast
    rw [← ha]
    field_simp
    ring
  have repr : ((b:ℝ)^l)*(m:ℝ) = d*((b:ℝ)-1)*
      (cost p b h (n+l) t - V p b h (n+l+t)/(b:ℝ)^t) := by
    rw [identity,hz,suffix p b h (n+l) t hb]
    field_simp
    ring
  by_contra! fail
  have lo : (0:ℝ) < cost p b h (n+l) t - V p b h (n+l+t)/(b:ℝ)^t := by
    rw [sub_pos,div_lt_iff₀ (by positivity),mul_comm]
    exact fail
  have big : (0:ℝ) < (b:ℝ)^l*(m:ℝ) := by rw [repr]; positivity
  have pos : (0:ℤ) < m := by exact_mod_cast (pos_of_mul_pos_right big (by positivity))
  have one : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have up : (b:ℝ)^l * (m:ℝ) < (b:ℝ)^l := by
    rw [repr]
    exact (mul_le_mul_of_nonneg_left (sub_le_self _
      (div_nonneg positive (by positivity))) (by positivity)).trans_lt small
  exact (not_lt_of_ge (le_mul_of_one_le_right (by positivity) one)) up

def Windows (p : ℕ → ℕ) (b : ℕ) : Prop :=
  ∀ d : ℕ, 0 < d → ∃ h n l t : ℕ,
    (∀ i < l, p (n+i) ≡ h [MOD b^l]) ∧
    d*((b:ℝ)-1)*cost p b h (n+l) t < (b:ℝ)^l ∧
    0 ≤ V p b h (n+l+t) ∧ V p b h (n+l+t) < (b:ℝ)^t * cost p b h (n+l) t

theorem criterion (p : ℕ → ℕ) (b : ℕ) (hb : 2 ≤ b) (windows : Windows p b) :
    Irrational (series p b) := by
  by_contra rat
  obtain ⟨x,hx⟩ := exists_rat_of_not_irrational rat
  obtain ⟨h,n,l,t,cong,small,pos,bad⟩ := windows _ x.den_pos
  have integral : ∃ a : ℤ, (x.den:ℝ)*series p b=a := by
    refine ⟨x.num,?_⟩
    rw [hx,Rat.cast_def]
    field_simp [show (x.den:ℝ)≠0 by exact_mod_cast x.den_nz]
  exact (not_lt_of_ge (terminal p b h n l t x.den hb x.den_pos integral cong small pos)) bad

theorem pinned (hw : Windows (Nat.nth Nat.Prime) 2) : type_of% @Erdos251.erdos_251 := by
  have irr := criterion _ 2 (by decide) hw
  have half : series (Nat.nth Nat.Prime) 2 =
      (∑' i : ℕ, (Nat.nth Nat.Prime i:ℝ)/(2:ℝ)^i)/2 := by
    unfold series
    rw [← tsum_div_const]
    apply tsum_congr
    intro i
    norm_num [pow_succ,div_div]
  rw [half] at irr
  exact Irrational.of_div_ratCast (q := (2:ℚ)) (by exact_mod_cast irr)

#print axioms Nested251.prefix_class
#print axioms Nested251.terminal
#print axioms Nested251.criterion
#print axioms Nested251.pinned
end Nested251
