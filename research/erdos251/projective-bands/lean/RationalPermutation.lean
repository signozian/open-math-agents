import RelativeRate

/-!
A complete block of a reduced rational rotation is an exact
grid, including for a negative numerator. This is the starting
point for the small-rank discrepancy check.
-/
noncomputable section
namespace Projective251
open Finset Remote251 Erase251 Zero251 Limit251 Average251 Interval251
open Classical

def around (z : ℚ) : Finset ℤ := Ico 0 (z.den:ℤ)
def rotate (z : ℚ) (i : ℤ) := (-i*z.num)%(z.den:ℤ)

theorem rotation_image (z : ℚ) : (around z).image (rotate z) = around z := by
  ext t
  rw [mem_image]
  have p : (0:ℤ) < z.den := by exact_mod_cast z.den_pos
  constructor
  · rintro ⟨i,_,rfl⟩
    exact mem_Ico.mpr ⟨Int.emod_nonneg _ p.ne',Int.emod_lt_of_pos _ p⟩
  intro h
  obtain ⟨l,r⟩ := mem_Ico.mp h
  obtain ⟨j,u,a,e⟩ := residue_choice z (-t)
  refine ⟨j,mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
  rw [rotate,show -(j:ℤ)*z.num=t+(-a)*(z.den:ℤ) by linarith only [e],
    Int.add_mul_emod_self_right,Int.emod_eq_of_lt l r]

theorem arc_integer (x r : ℝ) (v : ℤ) : arc (x+v) r ↔ arc x r := by
  constructor
  · rintro ⟨i,a,b⟩
    refine ⟨i-v,?_⟩
    rw [Int.cast_sub]
    constructor <;> linarith only [a,b]
  rintro ⟨i,a,b⟩
  refine ⟨i+v,?_⟩
  rw [Int.cast_add]
  constructor <;> linarith only [a,b]

theorem adjusted_arc (z : ℚ) (i : ℤ) (y r : ℝ) :
    arc (y-(rotate z i:ℝ)/z.den) r ↔ arc (i*(z:ℝ)+y) r := by
  let k := (-i*z.num)/(z.den:ℤ)
  have a : rotate z i + (z.den:ℤ)*k = -i*z.num := Int.emod_add_mul_ediv _ _
  have v : (rotate z i:ℝ) + z.den*(k:ℝ) = -(i:ℝ)*z.num := by exact_mod_cast a
  have w : (z.den:ℝ)*(z:ℝ) = (z.num:ℝ) := by exact_mod_cast z.den_mul_eq_num
  have p := z.den_pos
  have b : (rotate z i:ℝ)/z.den = -(i:ℝ)*z - k := by
    rw [div_eq_iff (by positivity : (z.den:ℝ) ≠ 0)]
    linarith only [v,congrArg (fun t : ℝ => (i:ℝ)*t) w]
  rw [b,show y-(-(i:ℝ)*z-k)=i*(z:ℝ)+y+k by ring,arc_integer]

theorem exact_mesh (z : ℚ) (y r : ℝ) {L : ℤ} (b : L ≤ z.den) (e : 2*(z.den:ℝ)*r=L) :
    (arcVisits (around z) z y r).card = L.toNat := by
  have p : (0:ℤ) < z.den := by exact_mod_cast z.den_pos
  have i : Set.InjOn (rotate z) ↑(around z) := injOn_of_card_image_eq (by rw [rotation_image])
  have u : (arcVisits (around z) z y r).image (rotate z) =
      (around z).filter fun t : ℤ => arc (y-(t:ℝ)/z.den) r := by
    ext t
    rw [mem_image,mem_filter]
    constructor
    · rintro ⟨j,h,rfl⟩
      obtain ⟨h,w⟩ := mem_filter.mp h
      exact ⟨by rw [← rotation_image];exact mem_image_of_mem _ h,(adjusted_arc z j y r).mpr w⟩
    rintro ⟨h,w⟩
    rw [← rotation_image] at h
    obtain ⟨j,k,rfl⟩ := mem_image.mp h
    exact ⟨j,mem_filter.mpr ⟨k,(adjusted_arc z j y r).mp w⟩,rfl⟩
  rw [← card_image_of_injOn (i.mono (show ↑(arcVisits (around z) z y r) ⊆
    (↑(around z) : Set ℤ) from fun _ h => (mem_filter.mp h).1)),u]
  exact arc_count p b (by simpa only [Int.cast_natCast] using e) _

end Projective251
#print axioms Projective251.rotation_image
#print axioms Projective251.arc_integer
#print axioms Projective251.adjusted_arc
#print axioms Projective251.exact_mesh
