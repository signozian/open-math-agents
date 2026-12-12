import Remote
import OneWindow

/-!
Comparison between a residue of a short prime-gap word and the size of the
following word. A positive signed excess is incompatible with an integral
multiple of the prime series. There is also a finite unconditional lower bound.
-/
noncomputable section
namespace Response251
open Finset Remote251
open OMA.R_Erdos251_erdos_251_R3_H1_R1 (band_budget integer_cost)

def width (j : ℕ) := j.log2 + (j.log2+1).log2 + 4
def budget (j : ℕ) := p (4*2^j) - p (2^j) + 1
def residue (n k d : ℕ) := 2^k - (d*word n k) % 2^k
def phi (x : ℝ) := 1 - 1/(1+x)
def back (n k d j : ℕ) : ℝ := (residue n k d:ℝ)/(d*j)
def front (n k j : ℕ) : ℝ := (word (n+k) k:ℝ)/(2^k*j)
def totalExcess (j d : ℕ) : ℝ :=
  let N := 2^j
  let k := width j
  (∑ i ∈ range N, (phi (back (N+i) k d j) - phi (front (N+i) k j))) -
    (budget j:ℝ)/(2^k*j)

theorem phi_le {x y e : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (he : 0 ≤ e)
    (bound : x - y ≤ e) : phi x - phi y ≤ e := by
  have ha : 0 < 1+x := by linarith
  have hb : 0 < 1+y := by linarith
  have id : phi x - phi y = (x-y)/((1+x)*(1+y)) := by
    unfold phi
    field_simp
    ring
  rw [id,div_le_iff₀ (by positivity)]
  have hp : (1:ℝ) ≤ (1+x)*(1+y) := by nlinarith
  exact bound.trans (le_mul_of_one_le_right he hp)

theorem phi_range {x : ℝ} (hx : 0 ≤ x) : 0 ≤ phi x ∧ phi x ≤ 1 := by
  unfold phi
  have h : (0:ℝ)<1+x := by linarith
  have hp := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) (show (1:ℝ)≤1+x by linarith)
  rw [div_one] at hp
  exact ⟨sub_nonneg.mpr hp,sub_le_self _ (by positivity)⟩

theorem band_mass (j a : ℕ) (hj : 8 ≤ j) (ha : a ≤ 2^j) :
    (∑ i ∈ range (2^j), G (2^j+i+a)) ≤ (budget j:ℝ) := by
  exact band_budget j a hj ha G G_pos G_succ
    (fun n => by linarith only [G_le_poly n, Nat.cast_nonneg (α := ℝ) n])

theorem width_ok (j : ℕ) (hj : 8 ≤ j) : width j + width j ≤ 2^j := by
  have h : 8*j+62 ≤ 2^j := by
    induction j,hj using Nat.le_induction with
    | base => decide
    | succ i _ ih => rw [pow_succ]; omega
  have a := Nat.log2_le_self j
  have b := Nat.log2_le_self (j.log2+1)
  unfold width
  omega

theorem front_error (n k j : ℕ) :
    G (n+k)/j - front n k j = G (n+(k+k))/(2^k*j) := by
  have eq := block_identity (n+k) k
  rw [Nat.add_assoc n k k] at eq
  unfold front
  rw [← div_div,← div_div,← sub_div]
  congr 1
  field_simp
  linarith

theorem back_upper (n k d j : ℕ) (hd : 0<d)
    (integral : ∃ z : ℤ, (d:ℝ)*G n = z) : back n k d j ≤ G (n+k)/j := by
  have eq : ((2^k:ℕ):ℝ)*((d:ℝ)*G n) - d*G (n+k) = ((d*word n k:ℕ):ℝ) := by
    push_cast
    linear_combination (d:ℝ)*(block_identity n k)
  have hg := G_pos (n+k)
  have card := integer_cost (by positivity : 0 < (2:ℕ)^k)
    (by positivity : 0 < (d:ℝ)*G (n+k)) eq integral
  unfold back residue
  rw [← div_div]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr
    (by rw [mul_comm (G (n+k))]; exact card)) (by positivity)

/-- Here d can be the full denominator, including any power of 2. -/
theorem rational_upper (j d : ℕ) (hj : 8≤j) (hd : 0<d)
    (integral : ∀ n : ℕ, ∃ z : ℤ, (d:ℝ)*G n = z) : totalExcess j d ≤ 0 := by
  let k := width j
  have one (n : ℕ) : phi (back n k d j) - phi (front n k j) ≤ G (n+(k+k))/(2^k*j) := by
    have hg := G_pos (n+(k+k))
    exact phi_le (by unfold back; positivity) (by unfold front; positivity)
      (by positivity) (by rw [← front_error]; linarith only [back_upper n k d j hd (integral n)])
  unfold totalExcess
  apply sub_nonpos.mpr
  refine (sum_le_sum (s := range (2^j)) (fun i _ => one (2^j+i))).trans ?_
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right (band_mass j (k+k) hj (width_ok j hj)) (by positivity)

/-- This condition asks for one strict inequality per candidate denominator. -/
def Positive : Prop := ∀ d : ℕ, 0<d → ∃ j : ℕ, 8≤j ∧ 0 < totalExcess j d

theorem pinned (h : Positive) : type_of% @Erdos251.erdos_251 := by
  have irr : Irrational classicalTotal := by
    by_contra rat
    obtain ⟨x,hx⟩ := exists_rat_of_not_irrational rat
    have he (n : ℕ) : ∃ z : ℤ, (x.den:ℝ)*G n = z := by
      have repr : classicalTotal = (x.num:ℝ)/(2^0*(x.den:ℝ)) := by
        rw [hx,Rat.cast_def]; simp
      obtain ⟨z,hz⟩ := integer_at_rank (m := n) x.num x.den_pos (Nat.zero_le n) repr
      refine ⟨z,?_⟩
      rw [hz,mul_div_cancel₀ _ (show (x.den:ℝ)≠0 by exact_mod_cast x.den_nz)]
    obtain ⟨j,hj,hpos⟩ := h x.den x.den_pos
    exact (not_lt_of_ge (rational_upper j x.den hj x.den_pos he)) hpos
  change Irrational total
  rw [classicalTotal_eq] at irr
  exact Irrational.of_div_ratCast (q := (2:ℚ)) (by exact_mod_cast irr)

/-- If the positive integer multipliers eventually absorb every fixed
denominator, one strict positive score on arbitrarily late bands suffices. -/
theorem pinned_schedule (d : ℕ → ℕ) (large : ∀ j, 0 < d j)
    (divides : ∀ m : ℕ, 0 < m → ∃ j₀, ∀ j ≥ j₀, m ∣ d j)
    (often : ∀ s : ℕ, ∃ j ≥ s, 0 < totalExcess j (d j)) :
    type_of% @Erdos251.erdos_251 := by
  have irr : Irrational classicalTotal := by
    by_contra rat
    obtain ⟨x,hx⟩ := exists_rat_of_not_irrational rat
    obtain ⟨s,hs⟩ := divides x.den x.den_pos
    obtain ⟨j,hj,bad⟩ := often (max s 8)
    obtain ⟨v,hv⟩ := hs j (by omega)
    have integral (n : ℕ) : ∃ z : ℤ, (d j:ℝ)*G n = z := by
      have repr : classicalTotal = (x.num:ℝ)/(2^0*(x.den:ℝ)) := by
        rw [hx,Rat.cast_def]; simp
      obtain ⟨z,hz⟩ := integer_at_rank (m := n) x.num x.den_pos (Nat.zero_le n) repr
      refine ⟨v*z,?_⟩
      rw [hv,hz]
      push_cast
      field_simp [show (x.den:ℝ)≠0 by exact_mod_cast x.den_nz]
    exact (not_lt_of_ge (rational_upper j _ (by omega) (large j) integral)) bad
  change Irrational total
  rw [classicalTotal_eq] at irr
  exact Irrational.of_div_ratCast (q := (2:ℚ)) (by exact_mod_cast irr)

/-- A signed annulus for the scaled doubling orbit. -/
def shell (x H a b : ℝ) (i : ℕ) : Prop :=
  ∃ z : ℤ, a ≤ H*((2:ℝ)^i*x-z) ∧ H*((2:ℝ)^i*x-z) ≤ b

theorem separated {x H a b : ℝ} {i j h R : ℕ}
    (hH : 0 < H) (ha : 0 < a)
    (step : b < (2:ℝ)^h * a) (room : (2:ℝ)^(h*R)*b < H)
    (u : shell x H a b i) (v : shell x H a b j)
    (gap : i+h ≤ j) (span : j ≤ i+h*R) : False := by
  obtain ⟨z,lower,upper⟩ := u
  obtain ⟨w,lower',upper'⟩ := v
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show i ≤ j by omega)
  have size : h ≤ l ∧ l ≤ h*R := by omega
  have p := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) size.1
  have q := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) size.2
  let c : ℤ := w-2^l*z
  have id : H*(c:ℝ) = 2^l*(H*(2^i*x-z)) - H*(2^(i+l)*x-w) := by
    unfold c
    push_cast
    rw [pow_add]
    ring
  have pc : 0 < H*(c:ℝ) := by
    rw [id]
    exact sub_pos.mpr (upper'.trans_lt (step.trans_le (mul_le_mul p lower ha.le (by positivity))))
  have nc : H*(c:ℝ) < H := by
    rw [id]
    exact (sub_le_self _ (ha.le.trans lower')).trans_lt
      ((mul_le_mul q upper (ha.le.trans lower) (by positivity)).trans_lt room)
  have cp : (0:ℤ) < c := by exact_mod_cast (pos_of_mul_pos_right pc hH.le)
  have cl : (c:ℝ) < 1 := (mul_lt_mul_iff_right₀ hH).mp (by simpa using nc)
  have : c < 1 := by exact_mod_cast cl
  omega

theorem shell_count (x H a b : ℝ) (h R N : ℕ)
    (hH : 0 < H) (ha : 0 < a)
    (step : b < (2:ℝ)^h * a) (room : (2:ℝ)^(h*R)*b < H)
    (S : Finset ℕ) (hit : ∀ i ∈ S, i < N ∧ shell x H a b i) :
    S.card * (R+1) ≤ N+h*R := by
  let f (z : ℕ × ℕ) := z.1 + h*z.2
  have inj : Set.InjOn f (↑(S ×ˢ range (R+1))) := by
    rintro ⟨i,u⟩ hi ⟨j,v⟩ hj eq
    obtain ⟨hi,hu⟩ := Finset.mem_product.mp hi
    obtain ⟨hj,hv⟩ := Finset.mem_product.mp hj
    have hu' : u ≤ R := Nat.le_of_lt_succ (mem_range.mp hu)
    have hv' : v ≤ R := Nat.le_of_lt_succ (mem_range.mp hv)
    change i+h*u=j+h*v at eq
    have ul := Nat.mul_le_mul_left h hu'
    have vl := Nat.mul_le_mul_left h hv'
    rcases lt_trichotomy u v with uv | same | vu
    · have rel := Nat.mul_le_mul_left h (Nat.succ_le_of_lt uv)
      rw [Nat.mul_succ] at rel
      exact False.elim (separated hH ha step room (hit j hj).2 (hit i hi).2
        (by omega) (by omega))
    · subst v
      exact Prod.ext (by dsimp;omega) rfl
    · have rel := Nat.mul_le_mul_left h (Nat.succ_le_of_lt vu)
      rw [Nat.mul_succ] at rel
      exact False.elim (separated hH ha step room (hit i hi).2 (hit j hj).2
        (by omega) (by omega))
  have sub : (S ×ˢ range (R+1)).image f ⊆ range (N+h*R) := by
    intro n hn
    obtain ⟨⟨i,u⟩,hmem,rfl⟩ := mem_image.mp hn
    obtain ⟨hi,hu⟩ := mem_product.mp hmem
    exact mem_range.mpr (Nat.add_lt_add_of_lt_of_le (hit i hi).1
      (Nat.mul_le_mul_left h (Nat.le_of_lt_succ (mem_range.mp hu))))
  have hcard := card_le_card sub
  rw [card_image_of_injOn inj,card_product,card_range,card_range] at hcard
  exact hcard

theorem phase_identity (n k j d : ℕ) (hj : 0 < j) (hd : 0 < d) :
    ∃ z : ℤ, G (n+k)/j - back n k d j =
      ((2:ℝ)^k / (d*j)) * (2^n*((d:ℝ)*G 0)-z) := by
  let Q : ℕ := 2^k
  let u := d*word n k/Q
  have nat : residue n k d + d*word n k = Q*(1+u) := by
    change Q - d*word n k % Q + d*word n k = Q*(1+d*word n k/Q)
    have h := Nat.mod_add_div (d*word n k) Q
    have := Nat.mod_lt (d*word n k) (show 0 < Q by unfold Q; positivity)
    rw [mul_add,mul_one]
    omega
  have eq : (residue n k d:ℝ) + d*word n k = (2:ℝ)^k*(1+u) := by
    change _ = _ at nat
    simpa only [Q,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
      using congrArg (fun t : ℕ => (t:ℝ)) nat
  have init := block_identity 0 n
  rw [Nat.zero_add] at init
  refine ⟨(d:ℤ)*word 0 n + (1+(u:ℤ)),?_⟩
  simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_one,back]
  field_simp
  linear_combination -(d:ℝ)*(2:ℝ)^k*init - (d:ℝ)*(block_identity n k) - eq

/-- Finite lower bound, valid with no assumption on the arithmetic
distribution of the prime sequence. -/
theorem unconditional_lower (j d h R : ℕ) (a b : ℝ) (hj : 8 ≤ j) (hd : 0 < d)
    (ha : 0 < a) (hb : 0 < b)
    (step : b < (2:ℝ)^h * a)
    (room : (2:ℝ)^(h*R)*b < (2:ℝ)^(width j)/(d*j)) :
    let N : ℕ := 2^j;
    -((N:ℝ)*a + (budget j:ℝ)/(j*b) + ((N+h*R:ℕ):ℝ)/(R+1) +
      (budget j:ℝ)/(2^(width j)*j)) ≤ totalExcess j d := by
  classical
  let N := 2^j
  let k := width j
  let H := (2:ℝ)^k/(d*j)
  let x := (2:ℝ)^N * ((d:ℝ)*G 0)
  let y (i : ℕ) := G (N+i+k)/j - back (N+i) k d j
  let S := (range N).filter (fun i => a ≤ y i ∧ y i ≤ b)
  have hj0 : 0 < j := by omega
  have hH : 0 < H := by unfold H; positivity
  have hit (i : ℕ) (hi : i ∈ S) : i<N ∧ shell x H a b i := by
    obtain ⟨lt,low,high⟩ := mem_filter.mp hi
    obtain ⟨z,eq⟩ := phase_identity (N+i) k j d hj0 hd
    refine ⟨mem_range.mp lt,z,?_⟩
    have e : y i = H*(2^i*x-z) := by
      unfold y H x
      rw [eq,pow_add]
      ring
    rw [← e]
    exact ⟨low,high⟩
  have count := shell_count x H a b h R N hH ha step room S hit
  have size : (S.card:ℝ) ≤ ((N+h*R:ℕ):ℝ)/(R+1) := by
    apply (le_div_iff₀ (by positivity)).mpr
    exact_mod_cast count
  have each (i : ℕ) (hi : i ∈ range N) :
      phi (front (N+i) k j) - phi (back (N+i) k d j) ≤
      a + G (N+i+k)/(j*b) + (if i ∈ S then 1 else 0) := by
    have gp := G_pos (N+i+k)
    have ap : 0 ≤ front (N+i) k j := by unfold front; positivity
    have bp : 0 ≤ back (N+i) k d j := by unfold back; positivity
    have one : phi (front (N+i) k j) - phi (back (N+i) k d j) ≤ 1 :=
      (sub_le_self _ (phi_range bp).1).trans (phi_range ap).2
    have nn : 0 ≤ G (N+i+k)/(j*b) := by positivity
    split
    · linarith
    · rename_i out
      by_cases large : b < y i
      · have ge : 1 < G (N+i+k)/(j*b) := by
          rw [← div_div,lt_div_iff₀ hb,one_mul]
          unfold y at large
          linarith
        linarith
      have small : y i < a := by
        by_contra! h
        exact out (mem_filter.mpr ⟨hi,h,le_of_not_gt large⟩)
      have fg : front (N+i) k j ≤ G (N+i+k) / j :=
        sub_nonneg.mp ((front_error (N+i) k j).symm ▸
          (show 0 ≤ G (N+i+(k+k))/(2^k*j) by have := G_pos (N+i+(k+k)); positivity))
      unfold y at small
      exact (phi_le ap bp ha.le (by linarith)).trans (by linarith)
  have sum := sum_le_sum each
  have ind : (∑ i ∈ range N, if i ∈ S then (1:ℝ) else 0) = S.card := by
    rw [← sum_filter]
    have h : (range N).filter (fun i => i ∈ S) = S := by
      ext i
      simp only [mem_filter]
      exact and_iff_right_of_imp (fun h => (mem_filter.mp h).1)
    rw [h]
    simp
  rw [sum_sub_distrib,sum_add_distrib,ind,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,
    ← Finset.sum_div] at sum
  have total := band_mass j k hj (by have := width_ok j hj; unfold k; omega)
  have budget' := div_le_div_of_nonneg_right total (show 0 ≤ (j:ℝ)*b by positivity)
  change -((N:ℝ)*a+(budget j:ℝ)/(j*b)+((N+h*R:ℕ):ℝ)/(R+1)+(budget j:ℝ)/(2^k*j)) ≤
    (∑ i ∈ range N, (phi (back (N+i) k d j) - phi (front (N+i) k j))) -
    (budget j:ℝ)/(2^k*j)
  rw [sum_sub_distrib]
  change (∑ i ∈ range N, G (N+i+k))/(j*b) ≤ (budget j:ℝ)/(j*b) at budget'
  linarith only [sum,size,budget']

#print axioms Response251.rational_upper
#print axioms Response251.pinned
#print axioms Response251.pinned_schedule
#print axioms Response251.shell_count
#print axioms Response251.unconditional_lower
end Response251
