import ZeroScores

/-!
A finite translation of a rotation sum. The estimate uses a
single shift approximating a half turn. No distributional
assumption on the input is needed.
-/
noncomputable section
namespace Carry251
open Finset

theorem swap_strips (f : ℕ → ℝ) (n d : ℕ) :
    (∑ t ∈ Icc 1 n, (f t-f (t+d))) =
      ∑ t ∈ Icc 1 d, (f t-f (t+n)) := by
  have e (a : ℕ) (g : ℕ → ℝ) :
      ∑ t ∈ Icc 1 a, g t = ∑ t ∈ range a, g (1+t) := by
    rw [show Icc 1 a = Ico 1 (a+1) by ext; simp]
    rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel]
  let g (t : ℕ) := f (1+t)
  have x := sum_range_add g n d
  have y := sum_range_add g d n
  rw [add_comm d n] at y
  rw [e,e,sum_sub_distrib,sum_sub_distrib]
  simp only [g,show ∀ t : ℕ, 1+(n+t)=1+t+n by intro t; omega,
    show ∀ t : ℕ, 1+(d+t)=1+t+d by intro t; omega] at x y
  linarith only [x,y]

def cut (c x : ℝ) : ℝ := ⌊x+c+1/2⌋-⌊x+c⌋

theorem cut_complement (c x : ℝ) : cut c x + cut (c+1/2) x=1 := by
  unfold cut
  rw [← add_assoc x c (1/2),show x+c+1/2+1/2=x+c+1 by ring,Int.floor_add_one]
  push_cast
  ring

theorem cut_step {x : ℝ} {z : ℤ} {d : ℕ}
    (l : 1/2 ≤ (z:ℝ)-d*x) (c : ℝ) (t : ℕ) :
    cut c (t*x) ≤ (⌊(t:ℝ)*x+(c+1/2)⌋:ℝ)-
        (⌊((t+d:ℕ):ℝ)*x+(c+1/2)⌋:ℝ)+z := by
  have h : ⌊((t+d:ℕ):ℝ)*x+(c+1/2)-z⌋ ≤ ⌊(t:ℝ)*x+c⌋ := by
    apply Int.floor_mono
    push_cast
    linarith only [l]
  rw [Int.floor_sub_intCast] at h
  unfold cut
  rw [add_assoc ((t:ℝ)*x) c (1/2)]
  exact_mod_cast (by omega :
    ⌊(t:ℝ)*x+(c+1/2)⌋-⌊(t:ℝ)*x+c⌋ ≤
      ⌊(t:ℝ)*x+(c+1/2)⌋-⌊((t+d:ℕ):ℝ)*x+(c+1/2)⌋+z)

theorem cut_bound {x : ℝ} {z : ℤ} {d : ℕ}
    (l : 1/2 ≤ (z:ℝ)-d*x) (c : ℝ) (M : ℕ) :
    (∑ t ∈ Icc 1 M, cut c (t*x)) ≤ M*((z:ℝ)-d*x)+d := by
  let f (t : ℕ) : ℝ := ⌊(t:ℝ)*x+(c+1/2)⌋
  have y (t : ℕ) : f t - f (t+M) ≤ 1-(M:ℝ)*x := by
    have k := Int.lt_floor_add_one (((t+M:ℕ):ℝ)*x+(c+1/2))
    rw [Nat.cast_add] at k
    unfold f
    rw [Nat.cast_add]
    linarith only [k,Int.floor_le ((t:ℝ)*x+(c+1/2))]
  calc
    _ ≤ ∑ t ∈ Icc 1 M, (f t-f (t+d)+(z:ℝ)) :=
      sum_le_sum (fun t _ => cut_step l c t)
    _ = (∑ t ∈ Icc 1 d, (f t-f (t+M))) + M*(z:ℝ) := by
      rw [sum_add_distrib,swap_strips,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
    _ ≤ (∑ _t ∈ Icc 1 d, (1-(M:ℝ)*x)) + M*(z:ℝ) :=
      add_le_add_left (sum_le_sum (fun t _ => y t)) _
    _ = _ := by rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]; ring

end Carry251
#print axioms Carry251.swap_strips
#print axioms Carry251.cut_complement
#print axioms Carry251.cut_step
#print axioms Carry251.cut_bound
