import ExactModulus

/-!
The shorter word is one letter shorter. This makes the raw
difference odd and allows a representation by 2x+y-2z.
-/
noncomputable section
namespace Collision251
open Remote251 Finset Zero251 Erase251

def angled (i j k : ℕ) : ℤ := word i (k+1)-2*word j k

def residue (i j k : ℕ) : ℤ := angled i j k % 2^(k+1)

def correction (i j k : ℕ) : ℝ := 2*T (j+k)-T (i+(k+1))

theorem angular_identity (i j k : ℕ) (z : ℤ) :
    (2:ℝ)^(k+1)*diff classicalTotal i j z+correction i j k =
      ((angled i j k-2^(k+1)*link i j z:ℤ):ℝ) := by
  rw [orbit_tail,correction,angled]
  push_cast
  have p := word_tail i (k+1)
  rw [pow_succ] at p ⊢
  linarith only [p,word_tail j k]

theorem realized_residue (i j k : ℕ) :
    ∃ z : ℤ, (2:ℝ)^(k+1)*diff classicalTotal i j z+correction i j k =
      residue i j k := by
  let a := angled i j k
  let b : ℤ := 2^(k+1)
  let z := a/b+pre i-pre j
  have h : link i j z=a/b := by unfold link z; ring
  have u : a-b*(a/b)=a%b := by linarith only [Int.emod_add_mul_ediv a b]
  refine ⟨z,?_⟩
  rw [angular_identity,h]
  exact congrArg (fun x : ℤ => (x:ℝ)) u

theorem exact_residue {i j k : ℕ} {z : ℤ} {w : ℝ}
    (p : (2:ℝ)^(k+1)*diff classicalTotal i j z+correction i j k=w)
    (h : 0 ≤ w) (l : w < 2^(k+1)) : (residue i j k:ℝ)=w := by
  rw [angular_identity] at p
  let a := angled i j k
  let b : ℤ := 2^(k+1)
  let g := a-b*link i j z
  have u : 0 ≤ g := by
    have s : (0:ℝ) ≤ g := by rw [show (g:ℝ)=w from p]; exact h
    exact_mod_cast s
  have v : g < b := by
    have s : (g:ℝ) < 2^(k+1) := by rw [show (g:ℝ)=w from p]; exact l
    exact_mod_cast s
  have t := Int.emod_eq_of_lt u v
  change (a-b*link i j z)%b=g at t
  rw [Int.sub_mul_emod_self_left] at t
  change ((a%b:ℤ):ℝ)=w
  rw [t]
  exact p

theorem triple_match {A B : Finset ℕ} {i j k r x y z : ℕ}
    (p : kept A (i+(k+1))=k+1) (q : kept B (j+k)=k)
    (c : closed A (i+(k+1))=4*pre r+2*x+y)
    (d : closed B (j+k)=2*pre r+z)
    (goal : residue i j k=2*(x:ℤ)+y-2*z) :
    Match A B (i+(k+1)) (j+k) := by
  apply (full_mod p q).mpr
  rw [c,d]
  push_cast
  refine ⟨angled i j k / 2^(k+1),?_⟩
  have t := Int.emod_add_mul_ediv (angled i j k) (2^(k+1))
  unfold residue at goal
  rw [goal] at t
  unfold angled at *
  linarith only [t]

end Collision251
#print axioms Collision251.angular_identity
#print axioms Collision251.realized_residue
#print axioms Collision251.exact_residue
#print axioms Collision251.triple_match
