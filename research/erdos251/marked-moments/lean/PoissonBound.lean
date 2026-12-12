import Arc
import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
For any polynomial of degree at most r, given in the falling factorial
basis and nonnegative on the natural numbers, bound its Poisson-weighted
first moment by its weighted mass times an explicit constant.
-/
noncomputable section
namespace MarkedSieve
open Finset

def poly (r : ℕ) (c : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range (r+1), c i * n.descFactorial i

def wt (l : ℝ) (n : ℕ) : ℝ := l^n/(n.factorial:ℝ)

def series (l : ℝ) (r : ℕ) (c : ℕ → ℝ) (z : ℂ) : ℂ :=
  Complex.exp (l*z)*∑ i ∈ range (r+1), ((c i*l^i:ℝ):ℂ)*z^i

def mass (l : ℝ) (r : ℕ) (c : ℕ → ℝ) : ℝ :=
  Real.exp l * ∑ i ∈ range (r+1), c i*l^i

def moment (l : ℝ) (r : ℕ) (c : ℕ → ℝ) : ℝ :=
  Real.exp l * ∑ i ∈ range (r+1), c i*l^i*(l+i)

theorem desc_series (z : ℂ) (i : ℕ) :
    HasSum (fun n : ℕ => (n.descFactorial i:ℂ)*(z^n/n.factorial))
      (Complex.exp z*z^i) := by
  apply (hasSum_nat_add_iff' i).mp
  have zero : ∑ j ∈ range i, (j.descFactorial i:ℂ)*(z^j/j.factorial) = 0 := by
    refine sum_eq_zero ?_
    intro j hj
    rw [Nat.descFactorial_of_lt (mem_range.mp hj),Nat.cast_zero,zero_mul]
  rw [zero,sub_zero,Complex.exp_eq_exp_ℂ]
  apply ((NormedSpace.expSeries_div_hasSum_exp z).mul_right (z^i)).congr_fun
  intro n
  have f : (n.factorial:ℂ)*(n+i).descFactorial i = (n+i).factorial := by
    exact_mod_cast (show n.factorial*(n+i).descFactorial i=(n+i).factorial by
      simpa using Nat.factorial_mul_descFactorial (Nat.le_add_left i n))
  have a : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  have b : ((n+i).factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (n+i)).ne'
  rw [pow_add]
  field_simp
  linear_combination z^n*z^i*f

theorem series_sum (l : ℝ) (r : ℕ) (c : ℕ → ℝ) (z : ℂ) :
    HasSum (fun n : ℕ => ((poly r c n*wt l n:ℝ):ℂ)*z^n) (series l r c z) := by
  have h := hasSum_sum (s := range (r+1)) (fun i _ =>
    (desc_series ((l:ℂ)*z) i).mul_left (c i:ℂ))
  have s : series l r c z =
      ∑ i ∈ range (r+1), (c i:ℂ)*(Complex.exp (l*z)*((l:ℂ)*z)^i) := by
    rw [series,mul_sum]
    refine sum_congr rfl ?_
    intro i _
    push_cast
    rw [mul_pow]
    ring
  rw [s]
  apply h.congr_fun
  intro n
  unfold poly wt
  push_cast
  rw [sum_mul,sum_mul]
  refine sum_congr rfl ?_
  intro i _
  rw [mul_pow]
  ring

theorem series_one (l : ℝ) (r : ℕ) (c : ℕ → ℝ) :
    series l r c 1 = mass l r c := by simp [series,mass]

theorem mass_sum (l : ℝ) (r : ℕ) (c : ℕ → ℝ) :
    HasSum (fun n => poly r c n*wt l n) (mass l r c) := by
  apply Complex.hasSum_ofReal.mp
  have h := series_sum l r c 1
  rw [series_one] at h
  exact h.congr_fun (fun n => by simp)

theorem desc_mul (i n : ℕ) :
    (n:ℝ)*n.descFactorial i = (n.descFactorial (i+1):ℝ)+i*n.descFactorial i := by
  by_cases small : n < i
  · rw [Nat.descFactorial_of_lt small,Nat.descFactorial_of_lt (show n < i+1 by omega)]
    simp
  rw [Nat.descFactorial_succ]
  push_cast [Nat.cast_sub (le_of_not_gt small)]
  ring

theorem moment_sum (l : ℝ) (r : ℕ) (c : ℕ → ℝ) :
    HasSum (fun n : ℕ => (n:ℝ)*(poly r c n*wt l n)) (moment l r c) := by
  have piece (i : ℕ) : HasSum (fun n : ℕ => (n.descFactorial i:ℝ)*wt l n)
      (Real.exp l*l^i) := by
    apply Complex.hasSum_ofReal.mp
    push_cast
    exact (desc_series (l:ℂ) i).congr_fun (fun n => by unfold wt; push_cast; rfl)
  have total := hasSum_sum (s := range (r+1)) (fun i _ =>
    ((piece (i+1)).add ((piece i).mul_left (i:ℝ))).mul_left (c i))
  have eq : moment l r c = ∑ i ∈ range (r+1),
      c i*(Real.exp l*l^(i+1)+i*(Real.exp l*l^i)) := by
    rw [moment,mul_sum]
    refine sum_congr rfl ?_
    intro i _
    ring
  rw [eq]
  apply total.congr_fun
  intro n
  rw [poly,sum_mul,mul_sum]
  refine sum_congr rfl ?_
  intro i _
  linear_combination (c i*wt l n)*desc_mul i n

theorem series_derivative (l : ℝ) (r : ℕ) (c : ℕ → ℝ) :
    HasDerivAt (series l r c) (moment l r c:ℂ) 1 := by
  have dy : HasDerivAt (fun z : ℂ => Complex.exp (l*z)) (Complex.exp l*l) 1 := by
    simpa using ((hasDerivAt_id' (1:ℂ)).const_mul (l:ℂ)).cexp
  have pq : HasDerivAt (fun z : ℂ => ∑ i ∈ range (r+1), ((c i*l^i:ℝ):ℂ)*z^i)
      (∑ i ∈ range (r+1), ((c i*l^i:ℝ):ℂ)*i) 1 := by
    apply HasDerivAt.fun_sum
    intro i _
    simpa using (hasDerivAt_pow i (1:ℂ)).const_mul ((c i*l^i:ℝ):ℂ)
  unfold series
  convert! dy.mul pq using 1
  unfold moment
  push_cast
  rw [mul_sum,mul_sum,mul_sum,←sum_add_distrib]
  refine sum_congr rfl ?_
  intro i _
  simp
  ring

theorem poisson_bound (l t : ℝ) (r : ℕ) (c : ℕ → ℝ) (hl : 0 ≤ l)
    (ht : 0 < t) (ht1 : t ≤ 1) (hp : ∀ n : ℕ, 0 ≤ poly r c n) :
    2*t*(∑' n : ℕ, (n:ℝ)*(poly r c n*wt l n)) ≤
      (1+t)*(r+2*l*t)*(∑' n : ℕ, poly r c n*wt l n) := by
  rw [(moment_sum l r c).tsum_eq,(mass_sum l r c).tsum_eq]
  have bd (z : ℂ) (hz : ‖z‖=1) : ‖series l r c z‖ ≤ mass l r c := by
    apply (series_sum l r c z).norm_le_of_bounded (mass_sum l r c)
    intro n
    have pos := mul_nonneg (hp n) (show 0 ≤ wt l n by unfold wt; positivity)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg pos,norm_pow,hz,one_pow,mul_one]
  exact derivative_bound l t _ _ r (fun i => ((c i*l^i:ℝ):ℂ)) (series l r c)
    (fun _ => rfl) (series_one l r c) (series_derivative l r c) bd ht ht1

#print axioms MarkedSieve.mass_sum
#print axioms MarkedSieve.moment_sum
#print axioms MarkedSieve.poisson_bound
end MarkedSieve
