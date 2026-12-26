import ZeroHit

/-!
For two hits, if a first omission occurs late, then the other mask
must omit a label nearby. Later omissions have too little influence
to move the value to another integer or to the same one.
-/
noncomputable section
namespace Zero251
open Erase251 Remote251 Finset
variable {A C : Finset ℕ} {n k b d i j : ℕ}

theorem radius_late {j : ℕ} (h : i < j) : radius j ≤ radius i/2 := by
  rw [← radius_next]
  exact radius_anti h

theorem Safe.early_cost (s : Safe n k b d) (ha : A ∈ sample n k d)
    (hi : i ∈ A) : radius (kept A i)/2 ≤ (d:ℝ)*(front A (2*n)-front A i) := by
  have lo := front_min (mem_sample.mp ha).1.1 hi
  have dp : (1:ℝ) ≤ d := by exact_mod_cast s.positive
  exact lo.trans (le_mul_of_one_le_left (le_trans (div_nonneg (radius_pos _).le (by norm_num) : (0:ℝ) ≤ radius (kept A i)/2)
    lo) dp)

theorem Safe.late_cost (s : Safe n k b d) (ha : A ∈ sample n k d)
    (h : i ≤ 2*n) {r : ℕ} (hr : r+b ≤ kept A i) :
    (d:ℝ)*(front A (2*n)-front A i) ≤ radius r/16 :=
  (mul_le_mul_of_nonneg_left (front_cap (mem_sample.mp ha).1.1 h)
    (Nat.cast_nonneg d)).trans (s.discount hr)

theorem kept_small (A : Finset ℕ) (i : ℕ) : kept A i ≤ i := by
  have := size_eq A i
  omega

theorem Safe.no_far (s : Safe n k b d) (ha : A ∈ sample n k d)
    (hc : C ∈ sample n k d) (hi : i ∈ A) (lt : i < n) (le : j ≤ 2*n)
    (f : front A i = front C j) (deep : b ≤ kept A i)
    (far : kept A i + b ≤ kept C j) : False := by
  obtain ⟨u,hu⟩ := s.near ha
  obtain ⟨v,hv⟩ := s.near hc
  obtain ⟨a₁,a₂⟩ := abs_le.mp hu
  obtain ⟨c₁,c₂⟩ := abs_le.mp hv
  have p := radius_pos (kept A i)
  have t := radius_late ((kept_small A i).trans_lt lt)
  have l := s.early_cost ha hi
  have z := s.late_cost hc le far
  have pos : (v:ℝ) < u := by linarith only [p,t,l,z,a₂,c₁,congrArg (fun x : ℝ => d*x) f]
  have eq : v+1 ≤ u := by
    have aux : v < u := by exact_mod_cast pos
    omega
  have eq' : (v:ℝ)+1 ≤ u := by exact_mod_cast eq
  have dn : 0+b ≤ kept A i := by omega
  have high := s.late_cost ha (by omega : i ≤ 2*n) dn
  have low := mul_le_mul_of_nonneg_left (Zero251.monotone C le) (Nat.cast_nonneg (α:=ℝ) d)
  have uo : radius 0 = 1 := by norm_num [radius]
  have limit := radius_anti (Nat.zero_le n)
  linarith only [eq',high,low,a₁,c₂,uo,limit,congrArg (fun x : ℝ => d*x) f]

end Zero251
#print axioms Zero251.Safe.early_cost
#print axioms Zero251.Safe.late_cost
#print axioms Zero251.Safe.no_far
