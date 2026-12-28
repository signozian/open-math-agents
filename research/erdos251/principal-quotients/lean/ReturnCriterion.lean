import RecordPrice

/-!
The exact remaining issue at zero. At any fixed requested saving
the estimate must be uniform in every positive length. The required
radius can depend on the saving.
-/
noncomputable section
namespace Principal251
open Finset
open Classical

open Remote251 Filter

def AtZero (x : ℝ) (k n : ℕ) : Prop :=
  ∀ M : ℕ, countZero x (1/2^n) M * (k+1) ≤ M

theorem zero_iff (x : ℝ) : Irrational x ↔ ∀ k : ℕ, ∃ n : ℕ, AtZero x k n := by
  constructor
  · intro h k
    have c : ∀ᶠ n : ℕ in atTop, ∀ b ∈ Icc 1 k, ¬inside (b*x) (2*(1/2^n)) := by
      rw [eventually_all_finset]
      intro b p
      have d := h.natCast_mul (show b ≠ 0 from Nat.ne_of_gt (mem_Icc.mp p).1)
      have v : (0:ℝ) < |(b:ℝ)*x-round ((b:ℝ)*x)| :=
        abs_pos.mpr (sub_ne_zero.mpr (d.ne_int _))
      have r := tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
      filter_upwards [r.eventually (gt_mem_nhds (half_pos v))] with n a
      rintro ⟨z,e⟩
      have u := (round_le _ _).trans e
      change ((1:ℝ)/2)^n < _ at a
      rw [div_pow,one_pow] at a
      linarith only [a,u]
    obtain ⟨n,f⟩ := c.exists
    have s : NoReturn x (1/2^n) k := fun i a b => f i (mem_Icc.mpr ⟨a,b⟩)
    exact ⟨n,s.count (by positivity)⟩
  intro h
  by_contra u
  obtain ⟨r,e⟩ := exists_rat_of_not_irrational u
  obtain ⟨n,g⟩ := h r.den
  have d := r.den_pos
  have p : inside (r.den*x) (1/2^n) := by
    have a : (r.den:ℝ)*x=r.num := by
      rw [e,Rat.cast_def]
      field_simp [show (r.den:ℝ) ≠ 0 by exact_mod_cast r.den_nz]
    exact ⟨r.num,by rw [a,sub_self,abs_zero];positivity⟩
  have s : 0 < countZero x (1/2^n) r.den :=
    card_pos.mpr ⟨r.den,mem_filter.mpr ⟨mem_Icc.mpr ⟨d,le_rfl⟩,p⟩⟩
  exact (Nat.lt_succ_self _).not_ge ((Nat.le_mul_of_pos_left _ s).trans (g r.den))

theorem pinned_return_iff : (type_of% @Erdos251.erdos_251) ↔
    ∀ k : ℕ, ∃ n : ℕ, AtZero total k n := zero_iff total

theorem SharpZero.saving {x : ℝ} {k q n : ℕ} (h : SharpZero x (1/2^n) q)
    (l : k < q) : AtZero x k n :=
  fun M => (Nat.mul_le_mul_left _ (show k+1 ≤ q from l)).trans (h.1 M)

set_option exponentiation.threshold 4194304
set_option maxRecDepth 8192

theorem zero_closed : AtZero total (2^40989) 40992 :=
  pinned_maximum.saving exact_counts.1

theorem standard_closed : AtZero classicalTotal (2^40990) 40992 :=
  standard_maximum.saving (by decide +kernel)

end Principal251
#print axioms Principal251.zero_iff
#print axioms Principal251.pinned_return_iff
#print axioms Principal251.SharpZero.saving
#print axioms Principal251.zero_closed
#print axioms Principal251.standard_closed
