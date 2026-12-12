import Local

/-!
Average the deterministic estimate first over a choice of marked cell
and then over a second shift. The latter bounds the entire charge by a
telescoping argument even when the trajectory has enormous heights.
-/

noncomputable section
namespace Cell251
open Finset

theorem avg_constant {R : ℕ} (hr : 0 < R) (x : ℝ) :
    avg R (fun _ => x) = x := by
  rw [avg,sum_const,card_range,nsmul_eq_mul,mul_div_cancel_left₀ _ (by positivity)]

theorem avg_mono (R : ℕ) {f g : ℕ → ℝ} (h : ∀ i < R, f i ≤ g i) :
    avg R f ≤ avg R g := by
  exact div_le_div_of_nonneg_right
    (sum_le_sum (fun i hi => h i (mem_range.mp hi))) (by positivity)

theorem avg_lower {R : ℕ} (hr : 0 < R) {f : ℕ → ℝ} {a : ℝ}
    (h : ∀ i < R, a ≤ f i) : a ≤ avg R f :=
  (avg_constant hr a).symm.le.trans (avg_mono R h)

theorem avg_plus (R : ℕ) (f g : ℕ → ℝ) :
    avg R (fun i => f i+g i) = avg R f+avg R g := by
  simp only [avg,sum_add_distrib,add_div]

theorem avg_times (R : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    avg R (fun i => c*f i) = c*avg R f := by
  simp only [avg,← Finset.mul_sum,mul_div_assoc]

theorem avg_divide (R : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    avg R (fun i => f i/c) = avg R f/c := by
  simp only [avg,← Finset.sum_div]
  ring

theorem avg_comm (A S : ℕ) (f : ℕ → ℕ → ℝ) :
    avg A (fun a => avg S (fun s => f a s)) = avg S (fun s => avg A (fun a => f a s)) := by
  simp only [avg,← Finset.sum_div]
  rw [sum_comm]
  ring

variable {b : Box}
def blockCost (v : Data) (b : Box) (z A : ℕ) :=
  avg A (fun j => cost v (z+j) b.L b.H)

def meanSquare (q : Plan b) (A z : ℕ) (w : ℕ → ℝ) :=
  avg A fun j => avg q.S fun s => (w (z+j+s))^2

def varianceCost (q : Plan b) (A z : ℕ) (w : ℕ → ℝ) :=
  avg A fun j => (avg q.S (fun s => w (z+j+s)) - 1)^2

def measured (v : Data) (q : Plan b) (A z : ℕ) (w : ℕ → ℝ) :=
  avg A fun j => avg q.S fun s => w (z+j+s)*output v q (z+j+s)

theorem mean_correct (x u : ℝ) (hx : 0 ≤ x) (hi : x ≤ 401) :
    coeff*x*u ≤ coeff*x + (1:ℝ)/100000 + (10:ℝ)^15*(u-1)^2 := by
  have a : coeff*x*u-coeff*x ≤ 200000*|u-1| := by
    have low : 0 ≤ coeff*x := by unfold coeff; positivity
    have above : coeff*x ≤ 200000 := by unfold coeff; linarith
    rw [show coeff*x*u-coeff*x=coeff*x*(u-1) by ring]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) low).trans
      (mul_le_mul_of_nonneg_right above (abs_nonneg _))
  have b := sq_nonneg ((10:ℝ)^10*|u-1|-1)
  rw [sub_sq, mul_pow, sq_abs] at b
  linarith only [a,b]

theorem first_average (v : Data) (q : Plan b) (z : ℕ) (w : ℕ → ℝ)
    (pos : ∀ t ≥ z, 0 ≤ w t) :
    avg q.S (fun s => w (z+s)*output v q (z+s)) ≤
      coeff*cost v z b.L b.H + 1/100000 +
      (10:ℝ)^15*(avg q.S (fun s => w (z+s)) - 1)^2 +
      (1/100000)*(avg q.S (fun s => (w (z+s))^2)/q.V) +
      ((10:ℝ)^15*q.V/2^q.n)*avg q.S (fun s => bill v (z+s) (3*q.E) b.H) := by
  have step := avg_mono q.S (fun s hs =>
    local_bound v q z s hs (w (z+s)) (pos _ (Nat.le_add_right _ _)))
  rw [avg_plus,avg_plus,avg_times,avg_times,avg_divide,avg_times] at step
  have h := cost_bounds v z b.L b.H
  have little := mean_correct _ (avg q.S (fun s => w (z+s))) h.1 h.2
  exact step.trans (add_le_add_left (add_le_add_left little _) _)

theorem shift_charge (v : Data) (q : Plan b) (z A : ℕ) (room : b.H ≤ A) :
    avg A (fun j => avg q.S (fun s => bill v (z+j+s) (3*q.E) b.H)) ≤ 12*q.E := by
  have pos := b.positive
  have ap : 0 < (A:ℝ) := pos.trans_le room
  have size : 3*q.E ≤ A := by
    have k : (b.L:ℝ) ≤ A := by linarith only [b.large,room,Nat.cast_nonneg (α:=ℝ) b.L]
    have a : b.L ≤ A := by exact_mod_cast k
    have c := q.contained
    omega
  rw [avg_comm]
  apply avg_le q.shift
  intro s _
  have bound := bill_slide v (z+s) A (3*q.E) b.H pos.le room size
  push_cast at bound
  simp only [show ∀ j, z+j+s=z+s+j by intro j;omega]
  rw [avg,div_le_iff₀ ap]
  linarith only [bound]

theorem shift_cost (v : Data) (q : Plan b) (z A : ℕ) (room : b.H ≤ A) :
    ((10:ℝ)^15*q.V/2^q.n)*
      avg A (fun j => avg q.S (fun s => bill v (z+j+s) (3*q.E) b.H)) ≤ 1/100000 := by
  have vp : 0 < q.V := lt_of_lt_of_le zero_lt_one q.variance
  apply (mul_le_mul_of_nonneg_left (shift_charge v q z A room)
    (by positivity : 0 ≤ (10:ℝ)^15*q.V/2^q.n)).trans
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have right : (0:ℝ) ≤ q.V*q.E := by positivity
  linarith only [q.reserve,right]

theorem averaged (v : Data) (q : Plan b) (z A : ℕ) (room : b.H ≤ A)
    (w : ℕ → ℝ) (pos : ∀ t ≥ z, 0 ≤ w t) :
    measured v q A z w ≤ coeff*blockCost v b z A+1/50000 +
      (10:ℝ)^15*varianceCost q A z w +
      (1/100000)*(meanSquare q A z w/q.V) := by
  have ap : 0 < A := by exact_mod_cast b.positive.trans_le room
  have a := avg_mono A (fun j (_ : j < A) =>
    first_average v q (z+j) w (fun t ht => pos t (by omega)))
  rw [avg_plus,avg_plus,avg_plus,avg_plus,avg_times,avg_constant ap,avg_times,
    avg_times,avg_divide,avg_times] at a
  unfold measured blockCost varianceCost meanSquare
  linarith only [a,shift_cost v q z A room]

#print axioms Cell251.first_average
#print axioms Cell251.shift_charge
#print axioms Cell251.averaged
end Cell251
