import CommonPower
import IntegerRay

/-!
An infinite sequence of overlapping approximations forces a
rational total. Thus the irrational alternative gives entire
intervals with no accepted scalar of any permitted order.
-/
noncomputable section
namespace LocalShift251
open Remote251 Zero251 Filter

def Bands (W : ℕ → ℕ) (P : ℕ → Prop) : Prop :=
  ∀ N : ℕ, ∃ a ≥ N, ∀ r : ℕ, a < r → r ≤ a + W a → ¬ P r

def AnyPulse (W : ℕ → ℕ) (r : ℕ) : Prop :=
  ∃ e : ℕ, 0 < e ∧ e ≤ W r ∧ Pulse r (W r) e

variable {W : ℕ → ℕ}

theorem no_unbounded {m : ℕ} (p : 0 < m) {z : ℤ}
    (irr : Irrational classicalTotal)
    (many : ∀ n : ℕ, ∃ w ≥ n, ∃ r e : ℕ, 0 < e ∧
      ∃ u : ℤ, Near r w e u ∧ (den r w e:ℝ)*z=(m:ℝ)*u) : False := by
  have nz : (m:ℝ)*classicalTotal ≠ z := (irr.natCast_mul p.ne').ne_int z
  let t := |(m:ℝ)*classicalTotal-z|
  have h : 0 < t := abs_pos.mpr (sub_ne_zero.mpr nz)
  obtain ⟨n,hn⟩ := exists_nat_gt (2*m/t)
  obtain ⟨w,hw,r,e,ep,u,c,g⟩ := many n
  have bp : (1:ℝ) ≤ den r w e := by exact_mod_cast den_pos r w ep
  have j : (den r w e:ℝ)*t = (m:ℝ)*|(den r w e:ℝ)*classicalTotal-u| := by
    have f : (den r w e:ℝ)*(m*classicalTotal-z) =
        (m:ℝ)*(den r w e*classicalTotal-u) := by linarith only [g]
    simpa only [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (den r w e)),
      abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) m)] using congrArg abs f
  have t₁ := mul_le_mul_of_nonneg_right bp h.le
  rw [one_mul,j] at t₁
  have len : (n:ℝ) ≤ 2^(7*w) := by
    have := Nat.lt_two_pow_self (n:=7*w)
    exact_mod_cast (show n ≤ 2^(7*w) by omega)
  have y := mul_le_mul len t₁ h.le (by positivity)
  have x := mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (α:=ℝ) m)
  rw [div_lt_iff₀ h] at hn
  linarith only [x,y,hn]

theorem Regular.absent (h : Regular W) (irr : Irrational classicalTotal) :
    Bands W (AnyPulse W) := by
  by_contra! dense
  unfold Bands at dense
  push Not at dense
  obtain ⟨N,dense⟩ := dense
  obtain ⟨k,g⟩ := eventually_atTop.1
    ((h.2.and h.near).and (h.grows.eventually (eventually_gt_atTop 0)))
  obtain ⟨a,l,_,e,ep,ew,z,s⟩ := dense (N+k) (by omega)
  have start := (g a (by omega)).1.2 e ew z s
  apply no_unbounded (den_pos a (W a) ep) (z:=z) irr
  intro n
  have follow (t : ℕ) : ∃ b ≥ a+t, ∃ f : ℕ, 0 < f ∧ f ≤ W b ∧
      ∃ u : ℤ, Near b (W b) f u ∧
      (den b (W b) f:ℝ)*z = (den a (W a) e:ℝ)*u := by
    induction t with
    | zero => exact ⟨a,le_rfl,e,ep,ew,z,start,rfl⟩
    | succ t ih =>
      obtain ⟨b,hb,f,fp,fw,u,c,eq⟩ := ih
      obtain ⟨d,b₁,b₂,i,ip,iw,v,r⟩ := dense b (by omega)
      have p := (g d (by omega)).1.2 i iw v r
      obtain ⟨⟨y,_⟩,pos⟩ := g b (by omega)
      obtain ⟨s₁,s₂⟩ := y d b₁ b₂
      have key := overlap c p pos b₁ b₂ s₁ s₂ fw iw
      refine ⟨d,by omega,i,ip,iw,v,p,?_⟩
      apply mul_left_cancel₀ (by exact_mod_cast (den_pos b (W b) fp).ne' :
        (den b (W b) f:ℝ) ≠ 0)
      linear_combination (den d (W d) i:ℝ)*eq + (den a (W a) e:ℝ)*key
  obtain ⟨m,hm⟩ := eventually_atTop.1 (h.grows.eventually (eventually_ge_atTop n))
  obtain ⟨b,hb,f,fp,_,x,c,eq⟩ := follow m
  exact ⟨W b,hm b (by omega),b,f,fp,x,c,eq⟩

end LocalShift251
#print axioms LocalShift251.no_unbounded
#print axioms LocalShift251.Regular.absent
