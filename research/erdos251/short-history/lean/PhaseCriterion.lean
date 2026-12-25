import PhaseContrast
import PhaseBudget

/-!
The criterion uses only finite values of the primes. Its arithmetic
hypothesis is open. The denominator multiplier may be chosen on each band.
-/
noncomputable section
namespace Phase251
open Finset Remote251

def amount (u : ℝ) (d k N : ℕ) : ℂ :=
  ∑ i ∈ range N, contrast u (N+i) (test u d k)

def allowance (u : ℝ) (d k N : ℕ) :=
  2 * fixedCost u (rate d k) k + gapCost u (rate d k) k * heightBudget N

theorem finite_comparison (u : ℝ) (d k N : ℕ) (hu : 1 ≤ u)
    (ok : Grid d) (hk : 1 ≤ k) (kn : k ≤ N) :
    ‖amount u d k N - N * signal u (rate d k) k‖ ≤ allowance u d k N := by
  have rate_nonneg : 0 ≤ rate d k := by unfold rate; positivity
  have cost : 0 ≤ gapCost u (rate d k) k := by
    unfold gapCost
    positivity
  have up := band_error (f := fun i => contrast u (N+i) (test u d k))
    (P := fun i => price u (rate d k) k (N+i))
    (e := fun i => remainder u (rate d k) k (N+i))
    (b := fun i => gapCost u (rate d k) k * G (N+i+1))
    (N := N) (L := signal u (rate d k) k) (C := fixedCost u (rate d k) k)
    (fun i _ => by rw [← Nat.add_assoc]; exact step u d k _ hu ok hk (by omega))
    (price_bound _ _ _ _ hu) (price_bound _ _ _ _ hu)
    (fun i _ => error_bound _ _ _ _ rate_nonneg (by omega))
  rw [← mul_sum] at up
  exact up.trans (add_le_add_right (mul_le_mul_of_nonneg_left (sum_heights N) cost) _)

def Discrepancy : Prop :=
  ∀ D : ℕ, 0 < D → ∃ (d k N : ℕ) (u : ℝ),
    D ∣ d ∧ 1 ≤ k ∧ k ≤ N ∧ 1 ≤ u ∧
    ‖amount u d k N‖ + allowance u d k N < N * ‖signal u (rate d k) k‖

theorem excludes_grid (u : ℝ) (d k N : ℕ) (hu : 1 ≤ u) (hk : 1 ≤ k) (kn : k ≤ N)
    (small : ‖amount u d k N‖ + allowance u d k N < N * ‖signal u (rate d k) k‖) :
    ¬ Grid d := by
  intro ok
  have e := finite_comparison _ _ _ _ hu ok hk kn
  have t := norm_sub_norm_le ((N:ℂ) * signal u (rate d k) k) (amount u d k N)
  rw [norm_sub_rev,norm_mul,Complex.norm_natCast] at t
  linarith

theorem phase_pinned (hyp : Discrepancy) : type_of% @Erdos251.erdos_251 := by
  have irr : Irrational classicalTotal := by
    by_contra rat
    obtain ⟨x,hx⟩ := exists_rat_of_not_irrational rat
    obtain ⟨d,k,N,u,dvd,hk,kn,hu,small⟩ := hyp x.den x.den_pos
    apply excludes_grid u d k N hu hk kn small
    obtain ⟨t,eq⟩ := dvd
    apply grid_of_integral d (x.num*t)
    rw [eq,hx,Rat.cast_def]
    push_cast
    field_simp [show (x.den:ℝ)≠0 by exact_mod_cast x.den_nz]
  change Irrational total
  rw [classicalTotal_eq] at irr
  exact Irrational.of_div_ratCast (q := (2:ℚ)) (by exact_mod_cast irr)

end Phase251
#print axioms Phase251.finite_comparison
#print axioms Phase251.excludes_grid
#print axioms Phase251.phase_pinned
