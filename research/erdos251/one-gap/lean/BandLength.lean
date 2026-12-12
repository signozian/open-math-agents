import Boundary

/-!
Explicit comparisons between the number of ranks and the physical length
of a band of consecutive primes. The lower bound uses the binomial theorem.
The upper bound follows the Chebyshev calculation of Boundary251.band_prime.
-/
noncomputable section
namespace BandLength251
open Finset Remote251 Response251 Real

def length (j : ℕ) := p (2*2^j) - p (2^j)

theorem product_bound (N : ℕ) :
    N^N ≤ 4^(p (2*N)-p N) * (p (2*N)).choose (p (2*N)-p N) := by
  let P := p (2*N)
  let D := P - p N
  let f (i : ℕ) := p (N+i+1)
  have prime (i : ℕ) : (f i).Prime := Nat.prime_nth_prime _
  have small : N^N ≤ ∏ i ∈ range N, f i := by
    have a (i : ℕ) (_hi : i ∈ range N) : N ≤ f i := by
      have := Nat.add_two_le_nth_prime (N+i+1)
      unfold f p
      omega
    simpa using (prod_le_prod (fun _ _ => Nat.zero_le N) a)
  have each (i : ℕ) (hi : i ∈ range N) :
      f i ∣ primorial D * P.choose D := by
    rcases le_or_gt (f i) D with h|h
    · exact dvd_mul_of_dvd_left ((prime i).dvd_primorial_iff.mpr h) _
    · have h1 : p N < f i := p_strictMono (show N < N+i+1 by omega)
      have h2 : f i ≤ P := p_strictMono.monotone (show N+i+1 ≤ 2*N by
        have := mem_range.mp hi
        omega)
      exact dvd_mul_of_dvd_right ((prime i).dvd_choose h (by unfold D; omega) h2) _
  have all : (∏ i ∈ range N, f i) ∣ primorial D * P.choose D := by
    apply prod_dvd_of_isRelPrime _ each
    intro i _ k _ h
    apply Nat.coprime_iff_isRelPrime.mp
    apply (Nat.coprime_primes (prime i) (prime k)).mpr
    exact fun eq => h (by have := p_strictMono.injective eq; omega)
  have pos := mul_pos (primorial_pos D) (Nat.choose_pos (show D ≤ P from Nat.sub_le _ _))
  exact (small.trans (Nat.le_of_dvd pos all)).trans (Nat.mul_le_mul_right _ (primorial_le_four_pow _))

theorem endpoint_bound (j : ℕ) (hj : 8 ≤ j) :
    (p (2*2^j):ℝ) ≤ 32*((2^j:ℕ):ℝ)*j := by
  let N := 2^j
  let q := p (2*N)
  have np : 0 < N := by unfold N; positivity
  have one : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from np)
  have qp : (2:ℝ) ≤ q := by
    have := Nat.add_two_le_nth_prime (2*N)
    change _ ≤ p (2*N) at this
    exact_mod_cast (show 2 ≤ q by unfold q; omega)
  have logq : 0 < log (q:ℝ) := log_pos (by linarith)
  have log2 : 0 < log 2 := log_pos (by norm_num)
  have cheb := Chebyshev.pi_ge q
  rw [show Nat.primeCounting q = 2*N+1 from Prior.pi_nth _, div_le_iff₀ logq] at cheb
  push_cast at cheb
  have size := Prior.nth_prime_le (2*N)
  change (q:ℝ) ≤ _ at size
  push_cast at size
  have logmax : log ((q:ℝ)+1) ≤ (2*(j:ℝ)+10)*log 2 := by
    have large : (q:ℝ)+1 ≤ (2:ℝ)^(2*j+10) := by
      rw [pow_add,mul_comm (2:ℕ) j,pow_mul,show (2:ℝ)^j = N by simp [N]]
      norm_num
      nlinarith [sq_nonneg ((N:ℝ)-1)]
    have r := log_le_log (by positivity : 0 < (q:ℝ)+1) large
    rw [log_pow] at r
    push_cast at r
    exact r
  have lq := (log_le_log (by linarith : 0 < (q:ℝ)) (by linarith : (q:ℝ) ≤ q+1)).trans logmax
  have est : (q:ℝ) ≤ (2*(N:ℝ)+2)*(2*(j:ℝ)+10) := by
    apply (mul_le_mul_iff_left₀ log2).mp
    have r := mul_le_mul_of_nonneg_left lq (by positivity : 0 ≤ 2*(N:ℝ)+1)
    linarith only [cheb,logmax,r]
  have nj : (8:ℝ) ≤ j := by exact_mod_cast hj
  have upper : (q:ℝ) ≤ 4*(N:ℝ)*(4*(j:ℝ)) :=
    est.trans (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity))
  change (q:ℝ) ≤ 32*(N:ℝ)*j
  nlinarith only [upper,mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) (Nat.cast_nonneg (α:=ℝ) j)]

theorem short_choose (P D : ℕ) (h : D ≤ P) :
    log (P.choose D:ℝ) ≤ (P:ℝ)/128 + 7*(D:ℝ)*log 2 := by
  have cp : 0 < (P.choose D:ℝ) := by exact_mod_cast Nat.choose_pos h
  have a : ((1:ℝ)/128)^D * 1^(P-D) * P.choose D ≤ (1/128+1:ℝ)^P := by
    rw [add_pow]
    exact single_le_sum (f := fun m => ((1:ℝ)/128)^m * 1^(P-m) * P.choose m)
      (fun i _ => by positivity) (mem_range.mpr (by omega))
  rw [one_pow,mul_one] at a
  have u := log_le_log (by positivity) a
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,one_div,
    log_inv,show (128:ℝ) = 2^7 by norm_num,log_pow] at u
  push_cast at u
  have b := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
    (by norm_num : (0:ℝ) < 1/128+1)) (Nat.cast_nonneg (α:=ℝ) P)
  norm_num at u b
  linarith only [u,b]

theorem lower_length (j : ℕ) (hj : 8 ≤ j) :
    ((2^j:ℕ):ℝ)*j ≤ 18*(length j:ℝ) := by
  let N := 2^j
  let P := p (2*N)
  let D := length j
  have np : 0 < N := by unfold N; positivity
  have le : D ≤ P := Nat.sub_le _ _
  have cp : 0 < (P.choose D:ℝ) := by exact_mod_cast Nat.choose_pos le
  have u : (N:ℝ)^N ≤ 4^D * (P.choose D:ℝ) := by
    exact_mod_cast product_bound N
  have v := log_le_log (by positivity) u
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,
    show (4:ℝ) = 2^2 by norm_num,log_pow] at v
  have logN : log (N:ℝ) = (j:ℝ) * log 2 := by
    rw [show (N:ℝ) = 2^j by simp [N],log_pow]
  rw [logN] at v
  push_cast at v
  have ep : (P:ℝ) ≤ 32*(N:ℝ)*j := endpoint_bound j hj
  have low : (1:ℝ)/2 ≤ log 2 := by linarith [log_two_gt_d9]
  have b := mul_le_mul_of_nonneg_left low (show 0 ≤ (N:ℝ)*j by positivity)
  change (N:ℝ)*j ≤ 18*(D:ℝ)
  apply (mul_le_mul_iff_left₀ (show 0 < log 2 by linarith)).mp
  linarith only [b,v,short_choose P D le,ep]

#print axioms BandLength251.product_bound
#print axioms BandLength251.lower_length
end BandLength251
