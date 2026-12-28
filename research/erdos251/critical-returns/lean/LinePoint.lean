import StripIndex

/-!
A determinant of one gives a bijection of integer coordinates.
Fixing the first coordinate and a half of the arc then selects
exactly one point, including on the central alignment.
-/
noncomputable section
namespace Return251
open Finset Principal251
open Classical

variable {x r : ℝ} {p : ℤ} {q : ℕ}

theorem Critical.make (g : Critical x r p q) (h d : ℤ) (s : d = -1 ∨ d = 0) :
    ∃ m : ℤ, touched x r m ∧ level r m = 2*h+d := by
  obtain ⟨a,c,k⟩ := g.primitive
  obtain ⟨t,y⟩ := line_exists g.active (h*(a*x-c)) d
  let m := h*a+t*q
  let z := h*c+t*p
  have f : line p q m z = h := by
    unfold line m z
    linear_combination h*k
  have e : (m:ℝ)*x-z = h*(a*x-c)+t*r := by
    unfold m z
    push_cast
    rw [← g.residual]
    ring
  rw [← e] at y
  obtain ⟨u,v⟩ := g.of_half s y
  exact ⟨m,⟨z,u⟩,by rw [v,f]⟩

theorem Critical.onto (g : Critical x r p q) (j : ℤ) :
    ∃ m : ℤ, touched x r m ∧ level r m=j := by
  let h := (j+1)/2
  have w : j-2*h = -1 ∨ j-2*h = 0 := by unfold h;omega
  simpa only [add_sub_cancel] using g.make h (j-2*h) w

theorem Critical.coordinates (g : Critical x r p q) {a c : ℤ}
    (f : (q:ℤ)*c-p*a=1) (m z : ℤ) :
    m=line p q m z*a+(m*c-z*a)*q ∧
    (m:ℝ)*x-z = (line p q m z:ℝ)*(a*x-c) + ((m*c-z*a:ℤ):ℝ)*r := by
  have y : m=line p q m z*a+(m*c-z*a)*q := by
    unfold line
    linear_combination -m*f
  refine ⟨y,?_⟩
  have e : z=line p q m z*c+(m*c-z*a)*p := by
    unfold line
    linear_combination -z*f
  have u := congrArg (Int.cast (R:=ℝ)) y
  have v := congrArg (Int.cast (R:=ℝ)) e
  rw [← g.residual]
  push_cast at u v ⊢
  linear_combination x*u-v

theorem Critical.injective (g : Critical x r p q) {m n : ℤ}
    (f : touched x r m) (h : touched x r n) (t : level r m = level r n) : m=n := by
  obtain ⟨z,y⟩ := f
  obtain ⟨w,v⟩ := h
  obtain ⟨a,c,k⟩ := g.primitive
  obtain ⟨d,l,i,b⟩ := g.half y
  obtain ⟨e,s,j,u⟩ := g.half v
  have z1 : line p q m z = line p q n w := by omega
  have z2 : e=d := by omega
  obtain ⟨a₁,a₂⟩ := g.coordinates k m z
  obtain ⟨b₁,b₂⟩ := g.coordinates k n w
  rw [a₂,z1] at b
  rw [b₂,z2] at u
  have x1 := line_unique g.active b u
  exact a₁.trans (by rw [z1,x1];exact b₁.symm)

end Return251
#print axioms Return251.Critical.make
#print axioms Return251.Critical.onto
#print axioms Return251.Critical.coordinates
#print axioms Return251.Critical.injective
