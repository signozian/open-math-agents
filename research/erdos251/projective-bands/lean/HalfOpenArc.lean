import StripPrice

/-!
A finite grid counts a half-open arc exactly whenever its
length is an integer number of mesh spacings. This avoids any
assumption on the position of a target at a boundary.
-/
noncomputable section
namespace Projective251
open Finset Remote251 Erase251 Zero251 Limit251 Average251 Interval251
open Classical

def arc (x r : ℝ) : Prop := ∃ z : ℤ, -r ≤ x-z ∧ x-z < r
def closedArc (x r : ℝ) : Prop := ∃ z : ℤ, |x-z| ≤ r

variable {K L : ℤ} {r x : ℝ}

theorem mod_injective (_h : 0 < K) (u : L ≤ K) (t : ℤ) :
    Set.InjOn (fun j => j%K) ↑(Ioc t (t+L)) := by
  intro i hi j hj e
  change i%K=j%K at e
  obtain ⟨a,b⟩ := mem_Ioc.mp hi
  obtain ⟨c,d⟩ := mem_Ioc.mp hj
  have z : K ∣ i-j := by
    refine ⟨i/K-j/K,?_⟩
    linarith only [Int.emod_add_mul_ediv i K,Int.emod_add_mul_ediv j K,e]
  rcases lt_trichotomy i j with f|f|f
  · have q : K ∣ j-i := by simpa using dvd_neg.mpr z
    have k := Int.le_of_dvd (by omega : 0 < j-i) q
    omega
  · exact f
  have k := Int.le_of_dvd (by omega : 0 < i-j) z
  omega

theorem grid_bounds (h : 0 < K) (x r : ℝ) (i z : ℤ) :
    (-r ≤ x - i/(K:ℝ) - z ∧ x - i/(K:ℝ) - z < r) ↔
      ⌊(x-r)*K⌋ < i+z*K ∧ i+z*K ≤ ⌊(x+r)*K⌋ := by
  rw [Int.floor_lt,Int.le_floor]
  push_cast
  have p : (0:ℝ) < K := by exact_mod_cast h
  rw [show x - (i:ℝ)/K - z = x-z-i/(K:ℝ) by ring]
  constructor
  · rintro ⟨a,b⟩
    have v := (div_le_iff₀ p).mp (show (i:ℝ)/K ≤ x-z+r by linarith only [a])
    have w := (lt_div_iff₀ p).mp (show x-z-r < (i:ℝ)/K by linarith only [b])
    constructor <;> linarith only [v,w]
  · rintro ⟨a,b⟩
    have v := (div_le_iff₀ p).mpr (show (i:ℝ) ≤ (x-z+r)*K by linarith only [b])
    have w := (lt_div_iff₀ p).mpr (show (x-z-r)*K < (i:ℝ) by linarith only [a])
    constructor <;> linarith only [v,w]

theorem arc_count (h : 0 < K) (u : L ≤ K) (v : 2*(K:ℝ)*r=L) (x : ℝ) :
    ((Ico 0 K).filter (fun i : ℤ => arc (x-(i:ℝ)/K) r)).card = L.toNat := by
  have w : ⌊(x+r)*K⌋ = ⌊(x-r)*K⌋+L := by
    rw [show (x+r)*K=(x-r)*K+(L:ℝ) by linarith only [v],Int.floor_add_intCast]
  let t := ⌊(x-r)*K⌋
  have eq : (Ico 0 K).filter (fun i : ℤ => arc (x-(i:ℝ)/K) r) =
      (Ioc t (t+L)).image (fun i => i%K) := by
    ext i
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨a,z,b⟩
      have l := (grid_bounds h x r i z).mp b
      rw [w] at l
      exact ⟨i+z*K,mem_Ioc.mpr l,by rw [Int.add_mul_emod_self_right,
        Int.emod_eq_of_lt (mem_Ico.mp a).1 (mem_Ico.mp a).2]⟩
    · rintro ⟨j,l,rfl⟩
      refine ⟨mem_Ico.mpr ⟨Int.emod_nonneg j h.ne',Int.emod_lt_of_pos j h⟩,j/K,?_⟩
      rw [grid_bounds h,w,mul_comm (j/K),Int.emod_add_mul_ediv]
      exact mem_Ioc.mp l
  rw [eq,card_image_of_injOn (mod_injective h u t),Int.card_Ioc,add_sub_cancel_left]

end Projective251
#print axioms Projective251.mod_injective
#print axioms Projective251.grid_bounds
#print axioms Projective251.arc_count
