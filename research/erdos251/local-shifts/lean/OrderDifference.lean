import AlignedRequest

/-!
Differences of two accepted omission counts test the original odd
denominator. This part only requires arithmetic and the finite cut.
-/
noncomputable section
namespace LocalShift251
open Filter Remote251

theorem subtract_counts {D e h : ℕ} (a : (D:ℤ) ∣ 2^e-1)
    (b : (D:ℤ) ∣ 2^(e+h)-1) : (D:ℤ) ∣ 2^h-1 := by
  have t := dvd_sub b (dvd_mul_of_dvd_right a ((2:ℤ)^h))
  rwa [show (2:ℤ)^(e+h)-1-2^h*(2^e-1)=2^h-1 by rw [pow_add]; ring] at t

def Orders (B : Rule) (r w : ℕ) :=
  (entries B r w).image fun x => x.1.card

theorem orders_pulse {B : Rule} {r w e : ℕ} (s : e ∈ Orders B r w) :
    0 < e ∧ e ≤ w ∧ Pulse r w e := by
  obtain ⟨⟨A,u⟩,g,eq⟩ := Finset.mem_image.mp s
  obtain ⟨v,t⟩ := mem_entries.mp g
  subst e
  exact ⟨v.2.1,v.bound.2,accepted_pulse v.bound.1 t⟩

theorem observe_differences {W : ℕ → ℕ} (p : Regular W)
    {q : ℚ} (eq : classicalTotal = (q:ℝ)) :
    ∃ j D : ℕ, q.den = 2^j*D ∧ Nat.Coprime 2 D ∧ 0 < D ∧
      ∀ᶠ r in atTop, ∀ (B : Rule) (e h : ℕ),
        e ∈ Orders B r (W r) → e+h ∈ Orders B r (W r) → (D:ℤ) ∣ 2^h-1 := by
  obtain ⟨j,D,m,od,d,per⟩ := p.period eq
  refine ⟨j,D,m,od,d,?_⟩
  filter_upwards [per] with r t B e h a b
  obtain ⟨_,l,v⟩ := orders_pulse a
  obtain ⟨_,k,u⟩ := orders_pulse b
  exact subtract_counts ((t e l).mp v) ((t (e+h) k).mp u)

theorem adjacent_dyadic {W : ℕ → ℕ} (p : Regular W)
    {q : ℚ} (eq : classicalTotal = (q:ℝ))
    (hits : ∀ N : ℕ, ∃ r ≥ N, ∃ (B : Rule) (e : ℕ),
        e ∈ Orders B r (W r) ∧ e+1 ∈ Orders B r (W r)) :
    ∃ j : ℕ, q.den = 2^j := by
  obtain ⟨j,D,t,_,_,f⟩ := observe_differences p eq
  obtain ⟨N,g⟩ := eventually_atTop.1 f
  obtain ⟨r,b,B,e,a,h⟩ := hits N
  have d : (D:ℤ) ∣ 1 := by simpa using g r b B e 1 a h
  have u : D ∣ 1 := by exact_mod_cast d
  exact ⟨j,by simpa only [Nat.eq_one_of_dvd_one u,mul_one] using t⟩

end LocalShift251
#print axioms LocalShift251.subtract_counts
#print axioms LocalShift251.orders_pulse
#print axioms LocalShift251.observe_differences
#print axioms LocalShift251.adjacent_dyadic
