import OuterBudget

/-!
The margin is uniform over all finite omission locations in the
infinite series. A second version applies to any finite truncation
ending past the measured blocks.
-/
noncomputable section
namespace Average251
open Finset Remote251 Erase251 Zero251 Limit251
open Classical

variable {v m b : ℕ} {A : Finset ℕ} {x : ℝ}

theorem no_near_int (g : Measured) (p : 0 < b) (q : b ≤ 2^7296)
    (a : A.card ≤ 261843) (l : v+14721*A.card ≤ 14720*262143)
    (height : ∀ i ≤ 2^32, 0 ≤ walk A x i ∧ walk A x i ≤ (2:ℝ)^74) (z : ℤ) :
    radius (2^32) < |((2^v*b:ℕ):ℝ)*x-z| := by
  have hp : (0:ℝ)<((2^v*b:ℕ):ℝ) := by positivity
  let y := (z:ℝ)/((2^v*b:ℕ):ℝ)
  have eq : ((2^v*b:ℕ):ℝ)*y = z := mul_div_cancel₀ _ hp.ne'
  have c : clears (2^v*b) y := ⟨z,eq⟩
  have w := no_near_marker g p q a l height c
  rwa [mul_sub,eq] at w

theorem sparse_infinite (g : Measured) (p : 0 < b) (q : b ≤ 2^7296)
    (a : A.card ≤ 261843) (l : v+14721*A.card ≤ 14720*262143)
    (s : A ⊆ range m) (z : ℤ) :
    radius (2^32) < |((2^v*b:ℕ):ℝ)*front A m-z| := by
  apply no_near_int g p q a l _ z
  intro i r
  have w := complete_walk s i
  exact ⟨w.1,w.2.trans (measured_ceiling (by omega) r)⟩

theorem sparse_finite (g : Measured) (p : 0 < b) (q : b ≤ 2^7296)
    (a : A.card ≤ 261843) (l : v+14721*A.card ≤ 14720*262143)
    (u : 2^32 ≤ m) (s : A ⊆ range m) (z : ℤ) :
    radius (2^32) < |((2^v*b:ℕ):ℝ)*truncated A m-z| := by
  apply no_near_int g p q a l _ z
  intro i r
  have w := shifted_walk (x:=truncated A m) s (r.trans u)
    (at_end _ _).ge ((at_end _ _).le.trans (tail_height _).1)
  exact ⟨w.1,w.2.trans (measured_ceiling (by omega) r)⟩

theorem all_suffixes (g : Measured) (a : A.card ≤ 261843)
    (s : A ⊆ range m) {q : ℚ} (e : front A m = (q:ℝ)) : 2^7296 < q.den := by
  by_contra! small
  have t := sparse_infinite (v:=0) g q.den_pos small a (by omega) s q.num
  have v : (q.den:ℝ)*front A m = q.num := by
    rw [e,Rat.cast_def]
    field_simp [show (q.den:ℝ) ≠ 0 by exact_mod_cast q.den_nz]
  rw [pow_zero,one_mul,v,sub_self,abs_zero] at t
  exact t.not_ge (radius_pos _).le

end Average251
#print axioms Average251.sparse_infinite
#print axioms Average251.sparse_finite
#print axioms Average251.all_suffixes
