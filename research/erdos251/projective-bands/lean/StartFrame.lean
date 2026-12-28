import NoInfiniteFrame

/-!
Place any strict triple of rational witnesses and the matching
prime words in one common integral grid. This gives a fixed
nondegenerate frame for the rest of the argument.
-/
noncomputable section
namespace Projective251
open Finset Remote251 Erase251 Zero251 Limit251 Average251 Interval251
open Classical

variable {i n m : ℕ} {c d e : Point}

theorem ref_grid (l : i ≤ n) (a : 2^(2*n) ∣ m) : clears m (refSum i) := by
  have g : clears (2^(2*i)) (refSum i) := by
    refine ⟨bits i,?_⟩
    push_cast
    exact unroll _
  exact g.scale ((pow_dvd_pow 2 (by omega : 2*i ≤ 2*n)).trans a)

theorem witness_grid (b : c.q ∣ m) : clears m c.value :=
  clears.scale (b:=c.q) ⟨c.a,c.cancel⟩ b

theorem start_frame (n : ℕ) (l : c.value < d.value) (r : d.value < e.value) :
    ∃ F : Frame, F.good ≠ 0 ∧ F.on (refSum n) c.value ∧
      F.on (refSum (n+1)) d.value ∧ F.on (refSum (n+2)) e.value := by
  let M := 2^(2*(n+2))*c.q*d.q*e.q
  have p : 0 < M := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
    (by positivity : 0 < 2^(2*(n+2))) c.pos) d.pos) e.pos
  have a : 2^(2*(n+2)) ∣ M := dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  have b : c.q ∣ M := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have u : d.q ∣ M := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have v : e.q ∣ M := dvd_mul_left _ _
  exact make_frame (reference_strict (by omega : n < n+1))
    (reference_strict (by omega : n+1 < n+2)) l r p
    (ref_grid (by omega) a) (ref_grid (by omega) a) (ref_grid le_rfl a)
    (witness_grid b) (witness_grid u) (witness_grid v)

end Projective251
#print axioms Projective251.ref_grid
#print axioms Projective251.witness_grid
#print axioms Projective251.start_frame
