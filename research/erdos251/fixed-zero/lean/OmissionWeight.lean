import MovingCut

/-!
At every vertex the possible omission has a local weight. The sum of
the potentials of the two children, with this weight on the omission,
does not exceed the potential of the parent.
-/
noncomputable section
namespace Zero251

def gauge (B y : ℝ) : ℝ := if y < 0 then 0 else B / max B y

def odds (B H : ℝ) : ℝ := (2*B-H)/(2*(B+H))

variable {B H y : ℝ}

theorem gauge_unit (h : 0 < B) (a : 0 ≤ y) (b : y ≤ B) : gauge B y = 1 := by
  rw [gauge,if_neg a.not_gt,max_eq_left b,div_self h.ne']

theorem gauge_pos (h : 0 < B) (y : ℝ) : 0 ≤ gauge B y := by
  unfold gauge
  split
  · exact le_rfl
  · exact div_nonneg h.le (h.le.trans (le_max_left _ _))

theorem gauge_le (h : 0 < B) (y : ℝ) : gauge B y ≤ 1 := by
  unfold gauge
  split
  · norm_num
  · exact (div_le_one (lt_of_lt_of_le h (le_max_left _ _))).mpr (le_max_left _ _)

theorem odds_pos (b : 0 < B) (h : 0 < H) (s : H < 2*B) : 0 < odds B H :=
  div_pos (sub_pos.mpr s) (by positivity)

theorem gauge_drop (b : 0 < B) (h : 0 < H) (a : B ≤ y) :
    y * gauge H (y-B) ≤ B+H := by
  rw [gauge,if_neg (sub_nonneg.mpr a).not_gt,← mul_div_assoc]
  apply (div_le_iff₀ (lt_of_lt_of_le h (le_max_left _ _))).mpr
  have p := mul_le_mul_of_nonneg_left (le_max_left H (y-B)) b.le
  have q := mul_le_mul_of_nonneg_left (le_max_right H (y-B)) h.le
  linarith only [p,q]

theorem gauge_step (b : 0 < B) (h : 0 < H) (s : H < 2*B) (y : ℝ) :
    gauge H (2*y) + odds B H * gauge H (y-B) ≤ gauge B y := by
  by_cases k : y < 0
  · rw [gauge,if_pos (by linarith : 2*y < 0),gauge,if_pos (sub_neg.mpr (k.trans b)),
        gauge,if_pos k]
    simp
  by_cases a : B ≤ y
  · have l : 0 < y := b.trans_le a
    have t := mul_le_mul_of_nonneg_left (gauge_drop b h a) (odds_pos b h s).le
    have e : odds B H * (B+H) = (2*B-H)/2 := by
      unfold odds
      field_simp
    rw [e] at t
    have r : gauge H (2*y) = H/(2*y) := by
      rw [gauge,if_neg (by linarith : ¬ 2*y<0),max_eq_right (by linarith : H ≤ 2*y)]
    have q : gauge B y = B/y := by rw [gauge,if_neg k,max_eq_right a]
    rw [r,q,le_div_iff₀ l,add_mul,show H/(2*y)*y = H/2 by field_simp]
    linarith only [t]
  · have u : gauge H (y-B) = 0 := by rw [gauge,if_pos (by linarith : y-B < 0)]
    rw [gauge_unit b (le_of_not_gt k) (by linarith),u,mul_zero,add_zero]
    exact gauge_le h _

theorem sharp_odds (b : 0 < B) (h : 0 < H) {r : ℝ}
    (bound : ∀ y : ℝ, gauge H (2*y) + r*gauge H (y-B) ≤ gauge B y) :
    r ≤ odds B H := by
  have z := bound (B+H)
  rw [show B+H-B=H by ring,gauge_unit h h.le le_rfl,mul_one] at z
  have u : gauge H (2*(B+H)) = H/(2*(B+H)) := by
    rw [gauge,if_neg (by linarith : ¬ 2*(B+H)<0),max_eq_right (by linarith : H ≤ 2*(B+H))]
  have v : gauge B (B+H) = B/(B+H) := by
    rw [gauge,if_neg (by linarith : ¬ B+H<0),max_eq_right (by linarith : B ≤ B+H)]
  rw [u,v] at z
  unfold odds
  field_simp at z ⊢
  linarith

end Zero251
#print axioms Zero251.gauge_step
#print axioms Zero251.sharp_odds
