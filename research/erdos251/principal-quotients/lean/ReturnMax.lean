import ReturnProfile

/-!
There are precisely two maximizing positive lengths when the
first and second multiples hit but the third multiple misses.
-/
noncomputable section
namespace Principal251
open Finset
open Classical

variable {q : ℕ} {x r : ℝ}

theorem Isolated.maximum (h : Isolated x r q) (p : 0 < q) (l : 0 ≤ r)
    (u : inside (q*x) r) (v : inside (((2*q:ℕ):ℝ)*x) r)
    (w : ¬inside (((3*q:ℕ):ℝ)*x) r) : SharpZero x r q := by
  have y (k : ℕ) (z : k ∈ Icc 1 2) : inside (((k*q:ℕ):ℝ)*x) r := by
    obtain ⟨a,b⟩ := mem_Icc.mp z
    rcases (show k=1 ∨ k=2 by omega) with e|e
    · rw [e,one_mul];exact u
    rw [e];exact v
  obtain ⟨b,_,f⟩ := h.profile p l y w
  refine ⟨b,?_⟩
  intro M g
  rw [f M g]
  constructor
  · rintro ⟨k,z,e⟩
    obtain ⟨a,c⟩ := mem_Icc.mp z
    rcases (show k=1 ∨ k=2 by omega) with t|t
    · rw [t,one_mul] at e;exact Or.inl e
    rw [t] at e;exact Or.inr e
  rintro (e|e)
  · exact ⟨1,by decide,by rw [one_mul];exact e⟩
  exact ⟨2,by decide,e⟩

end Principal251
#print axioms Principal251.Isolated.maximum
