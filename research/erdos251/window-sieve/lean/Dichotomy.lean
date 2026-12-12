import Alignment

/-!
A finite test calibrated by the observed discarded word. The price for
each individual trial is specified from n and k. Selecting a valid trial
uses later data. All sufficiently late valid trials are identically one
under rationality. Irrationality forces arbitrarily late ranks at which
all valid trials vanish.
-/
noncomputable section
namespace Dichotomy251
open Remote251 Response251 Signal251 Predictor251 Alignment251

def price (n k : ℕ) : ℝ := (2:ℝ)^k/(16*factor n*factor (n+1))

def cap (e c : ℕ) : ℝ := ((word e c:ℝ)+100*((e:ℝ)+c+8)^2)/2^c

def Valid (n k c : ℕ) : Prop := 4 * cap (n+k) c ≤ price n k

def test (n k h : ℕ) : ℝ := ballot (n+k) k (factor n) (price n k) h

theorem price_pos (n k : ℕ) : 0 < price n k := by
  have p := factor_pos n
  have q := factor_pos (n+1)
  unfold price
  positivity

theorem cap_bounds (e c : ℕ) :
    G e ≤ cap e c ∧ cap e c ≤ G e + 100*((e:ℝ)+c+8)^2/2^c := by
  have upper := G_le_poly (e+c)
  push_cast at upper
  have bound : G (e+c) ≤ 100*((e:ℝ)+c+8)^2 := by
    nlinarith [Nat.cast_nonneg (α:=ℝ) e,Nat.cast_nonneg (α:=ℝ) c]
  have sub : cap e c-G e = (100*((e:ℝ)+c+8)^2-G (e+c))/2^c := by
    unfold cap
    field_simp
    linarith only [block_identity e c]
  have l := div_nonneg (sub_nonneg.mpr bound) (show (0:ℝ) ≤ 2^c by positivity)
  have r := div_le_div_of_nonneg_right (sub_le_self (100*((e:ℝ)+c+8)^2) (G_pos (e+c)).le)
    (show (0:ℝ) ≤ 2^c by positivity)
  constructor <;> linarith only [sub,l,r]

theorem cubic (k : ℕ) (hk : 10 ≤ k) : k^3 ≤ 2^k := by
  induction k,hk using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ (2:ℕ)]
    have h := Nat.pow_le_pow_left (show 10*(n+1) ≤ 11*n by omega) 3
    rw [mul_pow,mul_pow] at h
    nlinarith

theorem exists_valid (n : ℕ) : ∃ k c, Valid n k c := by
  let k := max (n+10) (57600*factor n*factor (n+1))
  have hk : 10 ≤ k := by unfold k; omega
  have hn : n+8 ≤ k := by unfold k; omega
  have big : 57600*factor n*factor (n+1) ≤ k := le_max_right _ _
  have p := factor_pos n
  have q := factor_pos (n+1)
  refine ⟨k,0,?_⟩
  unfold Valid cap price
  simp only [word,Nat.cast_zero,Nat.cast_add,zero_add,add_zero,pow_zero,div_one]
  rw [le_div_iff₀ (by positivity)]
  have l : ((n:ℝ)+k+8)^2 ≤ (3*(k:ℝ))^2 := by
    apply pow_le_pow_left₀ (by positivity)
    have h : (n:ℝ)+8 ≤ k := by exact_mod_cast hn
    linarith
  have u : 57600*(factor n:ℝ)*factor (n+1) ≤ k := by exact_mod_cast big
  calc
    _ ≤ 4*(100*(3*(k:ℝ))^2)*(16*factor n*factor (n+1)) := by gcongr
    _ = (k:ℝ)^2 * (57600*factor n*factor (n+1)) := by ring
    _ ≤ (k:ℝ)^2 * k := by gcongr
    _ ≤ (2:ℝ)^k := by rw [←pow_succ]; exact_mod_cast cubic k hk

theorem close_of_hit (n k c h : ℕ) (valid : Valid n k c) (hh : h ≤ g (n+k))
    (hit : test n k h ≠ 0) : Close (G 0) factor n := by
  let a := price n k
  let u := earlier (n+k) k (factor n)
  have ap : 0 < a := price_pos n k
  have d := factor_pos n
  have dp := factor_pos (n+1)
  have small : 4*G (n+k) ≤ a := (mul_le_mul_of_nonneg_left (cap_bounds (n+k) c).1
    (by norm_num : (0:ℝ)≤4)).trans valid
  have ge : (1:ℝ) ≤ g (n+k) := by exact_mod_cast g_pos _
  have hg : (h:ℝ) ≤ g (n+k) := by exact_mod_cast hh
  have step := G_succ (n+k)
  have pos := G_pos (n+k+1)
  have low : 0 < u := by
    have r : 0 < residue n k (factor n) := Nat.sub_pos_of_lt (Nat.mod_lt _ (by positivity))
    unfold u earlier back
    rw [Nat.add_sub_cancel]
    positivity
  have high : u < 2*a := by
    by_contra! hbig
    have large : 2 < (2*u-h-1)/a := (lt_div_iff₀ ap).mpr (by linarith)
    have large' : 2 < (2*u-h)/a := (lt_div_iff₀ ap).mpr (by linarith)
    have const (x : ℝ) (hx : 2 < x) : F x = 4/3 := by
      unfold F
      split_ifs <;> linarith
    apply hit
    change predict a (2*u-h) = 0
    rw [predict,const _ large',const _ large,sub_self,mul_zero]
  obtain ⟨z,hz⟩ := phase_identity n k 1 (factor n) (by decide) d
  rw [Nat.cast_one,div_one,mul_one] at hz
  have hu : u = back n k (factor n) 1 := by simp [u,earlier]
  rw [← hu] at hz
  have ab : |G (n+k)-u| ≤ 2*a := by rw [abs_le]; constructor <;> linarith [G_pos (n+k)]
  rw [hz,abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^k / factor n)] at ab
  refine ⟨z,?_⟩
  unfold a price at ab
  field_simp at ab
  rw [show (2:ℝ)^n*(factor n*G 0)=factor n*2^n*G 0 by ring]
  linarith only [ab]

theorem one_of_integral (n k c h : ℕ) (valid : Valid n k c) (hh : h ≤ g (n+k))
    (integral : ∃ z : ℤ, (factor n:ℝ)*G 0=z) : test n k h = 1 := by
  have ap := price_pos n k
  have d := factor_pos n
  have dp := factor_pos (n+1)
  have small : 4*G (n+k) ≤ price n k := (mul_le_mul_of_nonneg_left (cap_bounds (n+k) c).1
    (by norm_num : (0:ℝ)≤4)).trans valid
  have capQ : price n k ≤ (2:ℝ)^k/factor n := by
    unfold price
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith [show (1:ℝ) ≤ factor (n+1) by exact_mod_cast dp,Nat.cast_nonneg (α:=ℝ) (factor n)]
  unfold test ballot
  rw [predicted (n+k) k (factor n) (by omega) d integral (by linarith)]
  have ge : (1:ℝ) ≤ 2*G (n+k)-h := by
    linarith only [show (h:ℝ) ≤ g (n+k) by exact_mod_cast hh,G_succ (n+k),height_lower (n+k)]
  have lo : (2*G (n+k)-h)/price n k ≤ 2/3 := by
    rw [div_le_iff₀ ap]
    linarith [Nat.cast_nonneg (α:=ℝ) h]
  apply le_antisymm (predict_range _ _ ap).2
  have hhigh := predict_high _ _ ap ge
  rw [f,if_pos lo] at hhigh
  exact hhigh

def Silent (n : ℕ) : Prop :=
  ∀ k c : ℕ, Valid n k c → ∀ h ≤ g (n+k), test n k h = 0

def Full (n : ℕ) : Prop :=
  ∀ k c : ℕ, Valid n k c → ∀ h ≤ g (n+k), test n k h = 1

theorem rational_full (rat : ¬ (type_of% @Erdos251.erdos_251)) :
    ∃ N, ∀ n ≥ N, Full n := by
  change ¬Irrational total at rat
  obtain ⟨x,hx⟩ := exists_rat_of_not_irrational rat
  let y := x/2
  have yr : classicalTotal=(y:ℝ) := by
    rw [classicalTotal_eq,hx]
    simp [y]
  obtain ⟨N,hN⟩ := absorbs _ y.den_pos
  refine ⟨N,?_⟩
  intro n hn k c valid h hh
  apply one_of_integral n k c h valid hh
  obtain ⟨t,ht⟩ := hN n hn
  refine ⟨(t:ℤ)*y.num - factor n*(p 0:ℤ),?_⟩
  rw [G,T,pow_zero,one_mul,pre,← classicalTotal_eq,yr,Rat.cast_def,ht]
  push_cast
  field_simp [show (y.den:ℝ)≠0 by exact_mod_cast y.den_nz]
  ring

theorem irrational_silent (irr : type_of% @Erdos251.erdos_251) :
    ∀ N, ∃ n ≥ N, Silent n := by
  intro N
  by_contra! no
  have quiet (n : ℕ) (hn : N ≤ n) : Close (G 0) factor n := by
    by_contra failed
    exact no n hn (fun k c valid h hh => by
      by_contra hit
      exact failed (close_of_hit n k c h valid hh hit))
  obtain ⟨r,hr⟩ := glued (G 0) factor factor_pos factor_mono N quiet
  change Irrational total at irr
  apply irr.ne_rat (2*(r+(p 0:ℚ)))
  rw [G,T,pow_zero,one_mul,pre] at hr
  push_cast at hr ⊢
  linarith

theorem single_trial_iff (k c : ℕ → ℕ) (valid : ∀ n, Valid n (k n) (c n)) :
    (type_of% @Erdos251.erdos_251) ↔
    ∀ N, ∃ n ≥ N, test n (k n) (g (n+k n)) = 0 := by
  constructor
  · intro irr N
    obtain ⟨n,hn,hs⟩ := irrational_silent irr N
    exact ⟨n,hn,hs _ _ (valid n) _ le_rfl⟩
  · intro zeros
    by_contra rat
    obtain ⟨N,hN⟩ := rational_full rat
    obtain ⟨n,hn,zero⟩ := zeros N
    have one := hN n hn _ _ (valid n) _ le_rfl
    linarith

theorem pinned_iff : (type_of% @Erdos251.erdos_251) ↔ ∀ N, ∃ n ≥ N, Silent n := by
  constructor
  · exact irrational_silent
  intro zeros
  by_contra rat
  obtain ⟨N,hN⟩ := rational_full rat
  obtain ⟨n,hn,zero⟩ := zeros N
  obtain ⟨k,c,valid⟩ := exists_valid n
  have one := hN n hn _ _ valid _ le_rfl
  have none := zero _ _ valid _ le_rfl
  linarith

#print axioms Dichotomy251.rational_full
#print axioms Dichotomy251.irrational_silent
#print axioms Dichotomy251.single_trial_iff
#print axioms Dichotomy251.pinned_iff

#print axioms Dichotomy251.exists_valid
#print axioms Dichotomy251.close_of_hit
#print axioms Dichotomy251.one_of_integral
end Dichotomy251
