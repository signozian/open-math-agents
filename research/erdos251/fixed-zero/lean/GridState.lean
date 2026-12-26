import CoveringStrips

/-!
A near hit of a finite mask yields an exact integer trajectory on
every prefix of at most n retained labels. We use the integer representative from the hit and
bound its distance from two real trajectories at every cut.
-/
noncomputable section
namespace Zero251
open Erase251 Finset Remote251

def state (A : Finset ℕ) (d : ℕ) (z : ℤ) (i : ℕ) : ℤ :=
  2^(kept A i)*z - (d:ℤ)*closed A i

theorem state_step (A : Finset ℕ) (d : ℕ) (z : ℤ) (i : ℕ) :
    state A d z (i+1) = if i ∈ A then state A d z i else
      2*state A d z i - (d:ℤ)*p i := by
  unfold state
  rw [kept,closed]
  split
  · rfl
  · push_cast
    rw [pow_succ]
    ring

theorem state_error {A : Finset ℕ} {d i n : ℕ} {z : ℤ} {x : ℝ}
    (e : |(d:ℝ)*x - z| ≤ radius n/4) (h : kept A i ≤ n) :
    |(d:ℝ)*walk A x i - (state A d z i:ℝ)| ≤ 1/4 := by
  rw [expand_walk,state]
  push_cast
  rw [show (d:ℝ)*(2^(kept A i)*x-closed A i) -
      (2^(kept A i)*z-(d:ℝ)*closed A i) = 2^(kept A i)*(d*x-z) by ring,
      abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^(kept A i))]
  have a := radius_anti h
  have r := e.trans (div_le_div_of_nonneg_right a (by norm_num))
  rw [radius,div_right_comm] at r
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity)).mp r

def baseline (A : Finset ℕ) (d n P : ℕ) (z : ℤ) :=
  ∀ i ≤ n, (d:ℤ)*p i ≤ state A d z i ∧ state A d z i ≤ (d:ℤ)*P

theorem kept_mono (A : Finset ℕ) : Monotone (kept A) := by
  apply monotone_nat_of_le_succ
  intro i
  simp only [kept]
  split <;> omega

theorem path_bounds {A : Finset ℕ} {d n m : ℕ} {z : ℤ} (sub : A ⊆ range (2*n))
    (e : |(d:ℝ)*truncated A (2*n)-z| ≤ radius n/8)
    (cut : 8*d*cap n ≤ 2^(kept A (2*n)-n))
    (space : n ≤ kept A (2*n)) (le : m ≤ 2*n) (enough : kept A m ≤ n) :
    baseline A d m (p (2*n-1)) z := by
  have nt := (stop_cap A n).1
  have up := mul_le_mul_of_nonneg_left (stop_cap A n).2 (Nat.cast_nonneg (α:=ℝ) d)
  have u : (d:ℝ)*(cap n*radius (kept A (2*n))) ≤ radius n/8 := by
    have b : (8:ℝ)*d*cap n ≤ 2^(kept A (2*n)-n) := by exact_mod_cast cut
    have c := mul_le_mul_of_nonneg_right b (show 0 ≤ (2:ℝ)^n by positivity)
    rw [← pow_add,Nat.sub_add_cancel space] at c
    unfold radius
    field_simp
    linarith only [c]
  have e' : |(d:ℝ)*front A (2*n)-z| ≤ radius n/4 := by
    have l := mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) nt
    obtain ⟨a,c⟩ := abs_le.mp e
    exact abs_le.mpr ⟨by linarith only [a,l,radius_pos n],by linarith only [c,up,u]⟩
  intro i hi
  have hh : i ≤ 2*n := by omega
  have low := (front_valid sub).nonneg hh
  unfold excess at low
  have f := mul_le_mul_of_nonneg_left
    ((sub_nonneg.mp (G_nonneg i)).trans (sub_nonneg.mp low)) (Nat.cast_nonneg (α:=ℝ) d)
  have g := mul_le_mul_of_nonneg_left (cut_bounds (A:=A) hh).2 (Nat.cast_nonneg (α:=ℝ) d)
  have h := ((kept_mono A) hi).trans enough
  have rail := (abs_le.mp (state_error (A:=A) e' h)).2
  have rail' := (abs_le.mp (state_error (A:=A)
    (e.trans (by linarith only [radius_pos n] :
      radius n/8 ≤ radius n/4)) h)).1
  have t : (d:ℤ)*p i < state A d z i+1 := by
    have a : (d:ℝ)*p i < (state A d z i:ℝ)+1 := by linarith only [f,rail]
    exact_mod_cast a
  have q : state A d z i < (d:ℤ)*p (2*n-1)+1 := by
    have a : (state A d z i:ℝ) < (d:ℝ)*p (2*n-1)+1 := by linarith only [g,rail']
    exact_mod_cast a
  omega

end Zero251
#print axioms Zero251.state_step
#print axioms Zero251.state_error
#print axioms Zero251.path_bounds
