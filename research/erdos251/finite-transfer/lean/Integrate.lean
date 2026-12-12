import Averages

/-!
Finite weighted sample spaces. The measure at a node need not be
normalized. Every weight refers to a cell in the original coordinates.
-/

noncomputable section
namespace Cell251
open Finset
variable {Ω : Type} [Fintype Ω] {b : Box}

def mass (μ f : Ω → ℝ) := ∑ x, μ x * f x

theorem mass_mono {μ f g : Ω → ℝ} (pos : ∀ x, 0 ≤ μ x) (le : ∀ x, f x ≤ g x) :
    mass μ f ≤ mass μ g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (le x) (pos x)

theorem mass_plus (μ f g : Ω → ℝ) :
    mass μ (fun x => f x+g x) = mass μ f + mass μ g := by
  simp only [mass,mul_add,sum_add_distrib]

theorem mass_times (μ : Ω → ℝ) (a : ℝ) (f : Ω → ℝ) :
    mass μ (fun x => a*f x) = a*mass μ f := by
  unfold mass
  rw [Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem mass_divide (μ : Ω → ℝ) (a : ℝ) (f : Ω → ℝ) :
    mass μ (fun x => f x/a) = mass μ f/a := by
  simp only [mass,Finset.sum_div,mul_div_assoc]

theorem mass_const (μ : Ω → ℝ) (a : ℝ) :
    mass μ (fun _ => a) = (∑ x, μ x)*a := by rw [mass,Finset.sum_mul]

theorem mass_average (μ : Ω → ℝ) (A : ℕ) (f : Ω → ℕ → ℝ) :
    mass μ (fun x => avg A (f x)) = avg A (fun j => mass μ (fun x => f x j)) := by
  simp only [mass,avg,← mul_div_assoc,Finset.mul_sum,← Finset.sum_div]
  rw [sum_comm]

def expected (μ : Ω → ℝ) (v : Ω → Data) (b : Box) (z A : ℕ) :=
  mass μ (fun x => blockCost (v x) b z A)

def child (μ : Ω → ℝ) (w : Ω → ℕ → ℝ) (t : ℕ) := fun x => μ x * w x t

def weighted (μ : Ω → ℝ) (v : Ω → Data) (w : Ω → ℕ → ℝ)
    (q : Plan b) (A z : ℕ) :=
  mass μ (fun x => measured (v x) q A z (w x))

structure Moments (μ : Ω → ℝ) (w : Ω → ℕ → ℝ) (q : Plan b) (z A : ℕ) : Prop where
  positive : ∀ x, 0 ≤ μ x
  total : (∑ x, μ x) ≤ 2
  positive_w : ∀ x t, z ≤ t → 0 ≤ w x t
  square : mass μ (fun x => meanSquare q A z (w x)) ≤ q.V
  variance : mass μ (fun x => varianceCost q A z (w x)) ≤ 1/(10:ℝ)^20

theorem integrated (μ : Ω → ℝ) (v : Ω → Data) (w : Ω → ℕ → ℝ)
    (q : Plan b) (z A : ℕ) (room : b.H ≤ A) (mom : Moments μ w q z A) :
    weighted μ v w q A z ≤ coeff * expected μ v b z A + 1/10000 := by
  have up := mass_mono mom.positive (fun x =>
    averaged (v x) q z A room (w x) (mom.positive_w x))
  rw [mass_plus,mass_plus,mass_plus,mass_times,mass_const,mass_times,
    mass_times,mass_divide] at up
  have second : mass μ (fun x => meanSquare q A z (w x))/q.V ≤ 1 :=
    (div_le_one (lt_of_lt_of_le zero_lt_one q.variance)).mpr mom.square
  unfold weighted expected
  linarith only [up,mom.total,mom.variance,second]

theorem child_identity (μ : Ω → ℝ) (v : Ω → Data) (w : Ω → ℕ → ℝ)
    (q : Plan b) (t : ℕ) :
    mass μ (fun x => w x t * output (v x) q t) =
       expected (child μ w t) v q.next (t+q.D) q.D +
       401*expected (child μ w t) v q.next (t+q.E) q.E +
       mass (child μ w t) (fun x => signal (v x) q t) := by
  have a : mass μ (fun x => w x t * output (v x) q t) =
      mass (child μ w t) (fun x => output (v x) q t) := by
    simp only [mass,child,mul_assoc]
  rw [a]
  unfold output
  rw [mass_plus,mass_plus,mass_times]
  rfl

theorem lower_average (μ : Ω → ℝ) (v : Ω → Data) (w : Ω → ℕ → ℝ)
    (q : Plan b) (z A : ℕ) (room : b.H ≤ A) (y : ℝ)
    (lo : ∀ j < A, ∀ s < q.S,
        y ≤ mass μ (fun x => w x (z+j+s)*output (v x) q (z+j+s))) :
    y ≤ weighted μ v w q A z := by
  have ap : 0 < A := by exact_mod_cast b.positive.trans_le room
  unfold weighted measured
  rw [mass_average]
  apply avg_lower ap
  intro j hj
  rw [mass_average]
  exact avg_lower q.shift (lo j hj)

theorem rare (ν μ h : Ω → ℝ) (M : ℝ)
    (pos : ∀ x, 0 ≤ ν x) (mp : 0 < M) (small : mass ν h ≤ 1/(10000*M))
    (bounds : ∀ x, 0 ≤ h x ∧ h x ≤ 1) (f : Ω → ℝ)
    (density : ∀ x, μ x=ν x*f x) (square : mass ν (fun x => (f x)^2) ≤ M) :
    mass μ h ≤ 1/100 := by
  have individual (x : Ω) : 200*M*(f x*h x) ≤ (f x)^2+(100*M)^2*h x := by
    have clipped := mul_le_mul_of_nonneg_left (show (h x)^2 ≤ h x by
      nlinarith [(bounds x).1,(bounds x).2]) (sq_nonneg (100*M))
    nlinarith only [clipped,sq_nonneg (f x-100*M*h x)]
  have out := mass_mono pos individual
  rw [mass_times,mass_plus,mass_times] at out
  have id : mass ν (fun x => f x*h x) = mass μ h := by
    unfold mass
    exact sum_congr rfl fun i _ => by rw [density]; ring
  rw [id] at out
  have lift := mul_le_mul_of_nonneg_left small (sq_nonneg (100*M))
  rw [show (100*M)^2*(1/(10000*M))=M by field_simp; ring] at lift
  apply (mul_le_mul_iff_right₀ mp).mp
  linarith only [out,lift,square]

#print axioms Cell251.integrated
#print axioms Cell251.child_identity
#print axioms Cell251.rare
end Cell251
