import ArcEstimate

/-!
Test the first two or three bits of the same running word. The first
case uses a sample of at most 1.09 times the number of primes. The
second allows up to 1.41 times that number. The multiplier can be any
positive multiple of the scheduled factorial in the stated range.
-/

noncomputable section
namespace Boolean251
open Finset Remote251 Response251 Filter
open BandLength251 (length)
open Boundary251 (multiplier)

def sizeUnit (j t : ℕ) := (2:ℝ)^(width j)/(4*t)

structure Tuned (j t : ℕ) : Prop where
  tall : 10000 ≤ sizeUnit j t
  lower : (219/200)*(length j:ℝ) ≤ sizeUnit j t * 2^j
  upper : sizeUnit j t * 2^j ≤ (11/10)*(length j:ℝ)

def two (j t : ℕ) (S : Finset ℕ) :=
  fraction 4 (width j) t S - fraction 4 (width j) t (band j)

def three (j t : ℕ) (S : Finset ℕ) :=
  fraction 8 (width j+1) t S - fraction 8 (width j+1) t (band j)

def smallSample (j : ℕ) := survivors j (2^(12*j/25))
def largeSample (j : ℕ) := survivors j (fixedCut j)

def preset (j : ℕ) :=
  multiplier j * max 1 (25*2^(width j) / (76*j*multiplier j))

theorem small_cover (j : ℕ) : Covers j (smallSample j) := by
  refine survivors_cover j _ (le_trans ?_ (p_strictMono.id_le (2^j)))
  exact pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (show 12*j/25 ≤ j by omega)

theorem multiple_integral (j t : ℕ) (dv : multiplier j ∣ t)
    (start : ∃ z : ℤ, (multiplier j:ℝ)*G 0=z) :
    ∃ z : ℤ, (t:ℝ)*G 0=z := by
  obtain ⟨a,ha⟩ := start
  obtain ⟨l,rfl⟩ := dv
  refine ⟨(l:ℤ)*a,?_⟩
  push_cast
  rw [← ha]
  ring

theorem leading_two (j t : ℕ) (S : Finset ℕ) (hj : 32 ≤ j)
    (tp : 0 < t) (cal : Tuned j t) (cover : Covers j S)
    (thin : 100*S.card ≤ 109*2^j)
    (int : ∃ z : ℤ, (t:ℝ)*G 0=z) :
    3/50 < two j t S := by
  let H := sizeUnit j t
  have large : 10000 ≤ H := cal.tall
  have hp : 0 < H := by linarith
  let b : Profile := ⟨H,4*H,2/3,large,le_rfl,by norm_num,by norm_num,by ring⟩
  have cfg : b.Match 4 (width j) t := by
    constructor
    · change ((4:ℕ):ℝ)*H=4*H
      norm_num
    · change 4*(2^(width j)/(4*(t:ℝ)))*t=2^width j
      field_simp
  have lo : (219/200)*(length j:ℝ) ≤ H*2^j := cal.lower
  have up : H*2^j ≤ (11/10)*(length j:ℝ) := cal.upper
  have sp : 0 < (length j:ℝ) := by
    linarith only [up,show 0 < H*(2:ℝ)^j by positivity]
  have area : b.q*b.H*S.card ≤ length j := by
    have le : 100*(S.card:ℝ) ≤ 109*(2:ℝ)^j := by exact_mod_cast thin
    change ((1+2/3)/2)*H*S.card ≤ length j
    linarith only [up,sp,mul_le_mul_of_nonneg_left le hp.le]
  have fit : width j ≤ 2^j := by have := width_ok j (by omega);omega
  have r := b.advantage j S hj cover fit cfg (by change 4*H ≤ 8*H;linarith) area int
  change (2/3)*(H*2^j-length j)-H*2^j/800 ≤ (length j:ℝ)*two j t S at r
  apply (mul_lt_mul_iff_right₀ sp).mp
  linarith only [r,lo,up,sp]

theorem leading_three (j t : ℕ) (S : Finset ℕ) (hj : 32 ≤ j)
    (tp : 0 < t) (cal : Tuned j t) (cover : Covers j S)
    (thin : 100*S.card ≤ 141*2^j)
    (int : ∃ z : ℤ, (t:ℝ)*G 0=z) :
    1/40 < three j t S := by
  let H := sizeUnit j t
  have large : 10000 ≤ H := cal.tall
  have hp : 0 < H := by linarith
  let b : Profile := ⟨H,8*H,2/7,large,by linarith,by norm_num,by norm_num,by ring⟩
  have cfg : b.Match 8 (width j+1) t := by
    constructor
    · change ((8:ℕ):ℝ)*H=8*H
      norm_num
    · change 8*(2^(width j)/(4*(t:ℝ)))*t=2^(width j+1)
      rw [pow_succ]
      field_simp
      ring
  have lo : (219/200)*(length j:ℝ) ≤ H*2^j := cal.lower
  have up : H*2^j ≤ (11/10)*(length j:ℝ) := cal.upper
  have sp : 0 < (length j:ℝ) := by
    linarith only [up,show 0 < H*(2:ℝ)^j by positivity]
  have area : b.q*b.H*S.card ≤ length j := by
    have le : 100*(S.card:ℝ) ≤ 141*(2:ℝ)^j := by exact_mod_cast thin
    change ((1+2/7)/2)*H*S.card ≤ length j
    linarith only [up,sp,mul_le_mul_of_nonneg_left le hp.le]
  have fit : width j+1 ≤ 2^j := by
    have h := width_ok j (by omega)
    unfold width at h ⊢
    omega
  have r := b.advantage j S hj cover fit cfg le_rfl area int
  change (2/7)*(H*2^j-length j)-H*2^j/800 ≤ (length j:ℝ)*three j t S at r
  apply (mul_lt_mul_iff_right₀ sp).mp
  linarith only [r,lo,up,sp]

def TopSmall : Prop :=
  ∀ L : ℕ, ∃ j ≥ L, Tuned j (preset j) ∧
    ((100*(smallSample j).card ≤ 109*2^j ∧ two j (preset j) (smallSample j) ≤ 3/50) ∨
     (100*(largeSample j).card ≤ 141*2^j ∧ three j (preset j) (largeSample j) ≤ 1/40))

theorem top_pinned (hw : TopSmall) : type_of% @Erdos251.erdos_251 := by
  by_contra fail
  obtain ⟨L,hL⟩ := eventually_atTop.1 (Advantage251.scheduled_integral fail)
  obtain ⟨j,hj,cal,obs⟩ := hw (max 32 L)
  have int := multiple_integral j (preset j) (dvd_mul_right _ _) (hL j (by omega))
  have p : 0 < preset j := Nat.mul_pos (Boundary251.positive j)
    (lt_of_lt_of_le (by decide : 0 < (1:ℕ)) (le_max_left _ _))
  rcases obs with ⟨thin,low⟩|⟨thin,low⟩
  · exact (not_lt_of_ge low) (leading_two j _ _ (by omega) p cal (small_cover j) thin int)
  · exact (not_lt_of_ge low) (leading_three j _ _ (by omega) p cal (fixed_cover j) thin int)

#print axioms Boolean251.leading_two
#print axioms Boolean251.leading_three
#print axioms Boolean251.top_pinned
end Boolean251
