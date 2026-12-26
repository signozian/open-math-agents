import LayerMean

/-!
A pointwise upper bound for the real part of a product of phases.
Each term reads at most k coordinates. The cost bound uses only
one-coordinate averages under the independent reference.
-/
noncomputable section
namespace Report251
open Finset
variable {ι : Type*}

def upper (S : Finset ι) (k : ℕ) (z : ℂ) (f : ι → ℂ) :=
  (z * startLayers S f k).re + layer S (fun i => ‖f i‖) k

theorem brackets (S : Finset ι) (k : ℕ) (z : ℂ) (f : ι → ℂ)
    (hz : ‖z‖ = 1) (hf : ∀ i, ‖1+f i‖ = 1) :
    (z * ∏ i ∈ S, (1+f i)).re ≤ upper S k z f ∧
      upper S k z f ≤ (z * ∏ i ∈ S, (1+f i)).re + 2*layer S (fun i => ‖f i‖) k := by
  have a := Complex.abs_re_le_norm
    (z * ((∏ i ∈ S, (1+f i)) - startLayers S f k))
  rw [norm_mul,hz,one_mul,mul_sub,Complex.sub_re] at a
  have u := abs_le.mp (a.trans (unit_remainder S f k hf))
  unfold upper
  constructor <;> linarith

variable [Fintype ι] [DecidableEq ι] {T : ι → Type*}
  [∀ i, Fintype (T i)] [∀ i, Nonempty (T i)]

def referenceCost (g : (i : ι) → T i → ℂ) (k : ℕ) :=
  ‖∏ i, expectC (fun y => 1+g i y)‖ +
    2 * ((∑ i, avg (fun y => ‖g i y‖))^k / (k.factorial:ℝ))

theorem upper_mean (g : (i : ι) → T i → ℂ) (k : ℕ) (z : ℂ) (hz : ‖z‖ = 1)
    (hg : ∀ i y, ‖1+g i y‖ = 1) :
    avg (fun x : Row T => upper univ k z (fun i => g i (x i))) ≤ referenceCost g k := by
  let P (x : Row T) := (z * ∏ i, (1+g i (x i))).re
  let L (x : Row T) := layer univ (fun i => ‖g i (x i)‖) k
  let a (i : ι) := avg (fun y => ‖g i y‖)
  have pos : ∀ i, 0 ≤ a i := fun i => mul_nonneg (share_pos _).le
    (sum_nonneg fun _ _ => norm_nonneg _)
  have main : avg P ≤ ‖∏ i, expectC (fun y => 1+g i y)‖ := by
    unfold P
    rw [complex_product z (fun i y => 1+g i y)]
    exact (Complex.re_le_norm _).trans_eq (by rw [norm_mul,hz,one_mul])
  have err : avg L ≤ (∑ i, a i)^k / (k.factorial:ℝ) := by
    unfold L
    rw [layer_mean (fun i y => ‖g i y‖),le_div_iff₀ (by positivity),mul_comm]
    exact factorial_layer _ a _ pos
  have combine : avg (fun x => P x + 2 * L x) = avg P + 2 * avg L := by
    simp only [avg,sum_add_distrib,← mul_sum,mul_add]
    ring
  refine le_trans (b := avg (fun x => P x + 2 * L x)) ?_ ?_
  · exact avg_mono fun x => (brackets univ k z _ hz (fun i => hg i (x i))).2
  · rw [combine]
    exact add_le_add main (mul_le_mul_of_nonneg_left err (by norm_num))

end Report251
#print axioms Report251.brackets
#print axioms Report251.upper_mean
