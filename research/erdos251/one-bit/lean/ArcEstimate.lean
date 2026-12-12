import ArcTotal

/-!
The finite advantage between the two residue counts. The height term
is truncated at one period. The last ranks are charged separately.
-/

noncomputable section
namespace Boolean251.Profile
open Finset Remote251 Spectrum251
open BandLength251 (length)
variable (b : Profile) {M k d : ℕ}

theorem aggregate (j : ℕ) (hj : 32 ≤ j) (fits : k ≤ 2^j)
    (cfg : b.Match M k d) (int : ∃ z : ℤ, (d:ℝ)*G 0=z) :
    tally M k d (band j) ≤ b.q*b.H*b.hits (2^j) (2^j) -
      b.r*(b.H*2^j-length j) + ((guard j:ℝ)+1)*b.P+b.H+2+2*(2:ℝ)^j := by
  have cmp := b.total (2^j) (2^j) fits cfg int
  have ub := mul_le_mul_of_nonneg_left (b.clipped_le j hj) b.rates.1
  have cap := mul_le_mul_of_nonneg_right b.rates.2
    (show (0:ℝ) ≤ 1+((guard j:ℝ)+1)*b.P by have := b.ppos;positivity)
  have shape : (p (2^j+2^j):ℝ)-p (2^j)=length j := by
    rw [← two_mul,length,Nat.cast_sub (p_strictMono.monotone (by omega))]
  rw [shape] at cmp
  push_cast at cmp
  have u : tally M k d (band j) =
      ∑ y ∈ Ico (p (2^j)) (p (2^j+2^j)), check M k d y := by
    rw [← two_mul]
    rfl
  rw [u]
  linarith only [cmp,ub,cap,(b.primitive_range (2*G (2^j))).2,
    (b.primitive_range (2*G (2^j+2^j))).1]

theorem startup (j : ℕ) (hj : 32 ≤ j) (bound : b.P ≤ 8*b.H) :
    ((guard j:ℝ)+1)*b.P+b.H+2+2*(2:ℝ)^j ≤ b.H*2^j/800 := by
  have fit : (10000:ℝ)*((guard j:ℝ)+2) ≤ 2^j := by exact_mod_cast tail_room j hj
  have size := mul_le_mul_of_nonneg_right fit b.hpos.le
  have h := mul_le_mul_of_nonneg_left bound (show 0 ≤ (guard j:ℝ)+1 by positivity)
  have n := mul_le_mul_of_nonneg_right b.tall (show (0:ℝ) ≤ 2^j by positivity)
  linarith only [size,h,n,b.tall,show 0 ≤ (guard j:ℝ)*b.H by have := b.hpos; positivity]

theorem advantage (j : ℕ) (S : Finset ℕ) (hj : 32 ≤ j) (cover : Covers j S)
    (fits : k ≤ 2^j) (cfg : b.Match M k d) (bound : b.P ≤ 8*b.H)
    (thin : b.q*b.H*S.card ≤ length j)
    (int : ∃ z : ℤ, (d:ℝ)*G 0=z) :
    b.r*(b.H*2^j-length j)-b.H*2^j/800 ≤
      (length j:ℝ)*(fraction M k d S-fraction M k d (band j)) := by
  have sp : 0 < (S.card:ℝ) := by exact_mod_cast
    (lt_of_lt_of_le (by positivity) (population_lower cover))
  have lp : 0 < (length j:ℝ) := by
    have := (population_lower (j:=j) (S:=band j) ⟨Subset.rfl,fun _ h _ => h⟩)
    rw [size] at this
    exact_mod_cast (lt_of_lt_of_le (by positivity) this)
  have good := mul_le_mul_of_nonneg_left (b.selected j S cover fits cfg int)
    (mul_nonneg b.qpos b.hpos.le)
  have upper : b.q*b.H*tally M k d S ≤ (length j:ℝ)*fraction M k d S := by
    have nn : 0 ≤ tally M k d S := sum_nonneg fun _ _ => flag_lower _ _ _ _ _
    rw [fraction,← mul_div_assoc,le_div_iff₀ sp]
    linarith only [mul_le_mul_of_nonneg_right thin nn]
  have eq : (length j:ℝ)*fraction M k d (band j) = tally M k d (band j) := by
    rw [fraction,size,mul_div_cancel₀ _ lp.ne']
  rw [mul_sub (length j:ℝ),eq]
  linarith only [good,upper,b.aggregate _ hj fits cfg int,b.startup _ hj bound]

#print axioms Boolean251.Profile.aggregate
#print axioms Boolean251.Profile.startup
#print axioms Boolean251.Profile.advantage
end Boolean251.Profile
