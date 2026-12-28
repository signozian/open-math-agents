import ThreeErrors

/-!
In a sufficiently short triple the same smaller separation works
in every coordinate. The initial phase is arbitrary, and may be
different from one coordinate to the next.
-/
noncomputable section
namespace Return251
open Finset Principal251
open Classical

variable {i j k : ℕ} {x t r : ℝ}

theorem triple_short (s : 0 ≤ r) (p : i < j) (q : j < k)
    (h : ((k-i:ℕ):ℝ)*(2*r) < 1)
    (f : inside (i*x+t) r) (g : inside (j*x+t) r) (l : inside (k*x+t) r) :
    inside ((min (j-i) (k-j):ℕ)*x) r := by
  obtain ⟨z,d⟩ := f
  obtain ⟨y,e⟩ := g
  obtain ⟨w,b⟩ := l
  have a : (0:ℝ) < (j-i:ℕ) := by exact_mod_cast Nat.sub_pos_of_lt p
  have c : (0:ℝ) < (k-j:ℕ) := by exact_mod_cast Nat.sub_pos_of_lt q
  have tot : ((j-i:ℕ):ℝ)+((k-j:ℕ):ℝ) = ((k-i:ℕ):ℝ) :=
    by exact_mod_cast (show j-i+(k-j)=k-i by omega)
  let u := (i:ℝ)*x+t-z
  let v := (j:ℝ)*x+t-y
  let z' := (k:ℝ)*x+t-w
  obtain ⟨D,wD⟩ := short_determinant (x:=x) (s:=z) (y:=y) (z:=w) p q rfl rfl rfl
  have hD : ((k-j:ℕ):ℝ)*(v-u)-((j-i:ℕ):ℝ)*(z'-v)=D := by
    dsimp [u,v,z']
    linarith only [wD]
  have h0 : D = 0 := by
    by_contra no
    have f := determinant_bound a c d e b
    change |((k-j:ℕ):ℝ)*(v-u)-((j-i:ℕ):ℝ)*(z'-v)| ≤ _ at f
    rw [hD,tot] at f
    exact h.not_ge ((by exact_mod_cast Int.one_le_abs no : (1:ℝ) ≤ |(D:ℝ)|).trans f)
  rw [h0,Int.cast_zero] at hD
  rcases le_total (j-i) (k-j) with m|m
  · refine ⟨y-z,?_⟩
    rw [min_eq_left m,Nat.cast_sub p.le,Int.cast_sub,
        show ((j:ℝ)-i)*x-(y-z) = v-u by dsimp [v,u];ring]
    exact first_part a (by exact_mod_cast m) s d b hD
  refine ⟨w-y,?_⟩
  rw [min_eq_right m,Nat.cast_sub q.le,Int.cast_sub,
    show ((k:ℝ)-j)*x-(w-y) = z'-v by dsimp [v,z'];ring,abs_sub_comm]
  exact first_part (b:=((j-i:ℕ):ℝ)) c (by exact_mod_cast m) s b d (by
    change ((j-i:ℕ):ℝ)*(v-z')-((k-j:ℕ):ℝ)*(u-v)=0
    linarith only [hD])

end Return251
#print axioms Return251.triple_short
