import CirclePhase
import Remote

/-!
On the gap after prime n each test reads the elapsed distance h and
the preceding positions. It stops at the next prime. The same underlying
rule is used at the endpoint and at every integer in the gap.
-/
noncomputable section
namespace Phase251
open Finset Remote251

abbrev Rule := ℕ → ℕ → ℂ

def contrast (u : ℝ) (n : ℕ) (f : Rule) : ℂ :=
  f n (g n) - (∑ i ∈ range (g n), f n (i+1)) / (u:ℂ)

def observed (a : ℝ) (j n : ℕ) := rot (a * (word (n-j) j:ℝ) / 2^j)

def localTest (a : ℝ) (j : ℕ) : Rule :=
  fun n h => observed a j n * rot (a / 2^(j+1) * h)

def gain (u a : ℝ) : ℕ → ℂ
  | 0 => 1
  | j+1 => response u (a/2^(j+1)) * gain u a j

def transfer (u a : ℝ) : ℕ → Rule
  | 0 => fun _ _ => 0
  | j+1 => fun n h => response u (a/2^(j+1)) *
      (transfer u a j n h - factor u (a/2^(j+1)) * localTest a j n h)

def potential (u a : ℝ) : ℕ → ℕ → ℂ
  | 0 => fun _ => 0
  | j+1 => fun n => response u (a/2^(j+1)) * (potential u a j n + observed a j n)

@[simp] theorem observed_zero (a : ℝ) (n : ℕ) : observed a 0 n = 1 := by
  simp [observed,word]

theorem contrast_lin (u : ℝ) (n : ℕ) (f g' : Rule) (a b : ℂ) :
    contrast u n (fun j h => a * f j h + b * g' j h) =
      a * contrast u n f + b * contrast u n g' := by
  simp only [contrast,sum_add_distrib,← mul_sum]
  ring

theorem potential_bound (u a : ℝ) (hu : 1 ≤ u) (k n : ℕ) :
    ‖potential u a k n‖ ≤ (k:ℝ) := by
  induction k with
  | zero => simp [potential]
  | succ k ih =>
    rw [potential, norm_mul, Nat.cast_succ]
    have one : ‖observed a k n‖ = 1 := rot_unit _
    exact (mul_le_of_le_one_left (norm_nonneg _) (response_norm _ _ hu)).trans
      ((norm_add_le _ _).trans (add_le_add ih one.le))

theorem read_endpoint (a : ℝ) (j n : ℕ) (hj : j ≤ n) :
    localTest a j n (g n) = observed a (j+1) (n+1) := by
  have eq : word (n+1-(j+1)) (j+1) = 2*word (n-j) j+g n := by
    rw [word,Nat.add_sub_add_right,Nat.sub_add_cancel hj]
  rw [localTest,observed,observed,eq,← rot_add]
  congr 1
  push_cast
  rw [pow_succ]
  ring

theorem one_step (u a : ℝ) (hu : 1 ≤ u) (j n : ℕ) (hj : j ≤ n) :
    observed a (j+1) (n+1) = response u (a/2^(j+1)) *
      (observed a j n - factor u (a/2^(j+1)) * contrast u n (localTest a j)) := by
  let x := a/2^(j+1)
  have h : (1-rot (-x)) * (∑ i ∈ range (g n), localTest a j n (i+1)) =
      observed a (j+1) (n+1) - observed a j n := by
    rw [← read_endpoint a j n hj]
    simpa only [x,localTest,Nat.cast_add,Nat.cast_one] using
      backwards_sum (observed a j n) x (g n)
  have nz : (u:ℂ) ≠ 0 := by exact_mod_cast (show u ≠ 0 by linarith)
  have scale (z : ℂ) : factor u x * (z/(u:ℂ)) = (1-rot (-x)) * z := by
    unfold factor
    field_simp
  apply mul_left_cancel₀ (factor_ne u x hu)
  change (1-factor u x) * _ = (1-factor u x) * (response u x *
    (observed a j n - factor u x * contrast u n (localTest a j)))
  rw [response,← mul_assoc,mul_inv_cancel₀ (factor_ne u x hu),one_mul,contrast,
      read_endpoint a j n hj,mul_sub,scale,h]
  ring

theorem forward_identity (u a : ℝ) (hu : 1 ≤ u) (k n : ℕ) (hk : k ≤ n) :
    observed a k (n+1) = gain u a k + contrast u n (transfer u a k)
      + potential u a k n - potential u a k (n+1) := by
  induction k with
  | zero => simp [potential,gain,contrast,transfer]
  | succ k ih =>
    let x := a/2^(k+1)
    have eq : transfer u a (k+1) = fun j h =>
        response u x * transfer u a k j h +
        (-(response u x * factor u x)) * localTest a k j h := by
      funext j h
      rw [transfer]
      unfold x
      ring
    rw [one_step u a hu k n (by omega),eq,contrast_lin,gain,potential]
    dsimp only [x]
    rw [ih (by omega)]
    ring

end Phase251
#print axioms Phase251.potential_bound
#print axioms Phase251.forward_identity
