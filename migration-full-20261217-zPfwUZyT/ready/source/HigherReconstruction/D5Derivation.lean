import HigherReconstruction.D5Vector

/-!
# The coefficient partial derivatives are derivations, including on infinite series
-/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal
open MvPowerSeries (monomial C X)
open V
variable {K : Type*} [Field K]

theorem deriv_C (u : V) (a : K) : deriv u (C a) = 0 := by
  change deriv u (monomial 0 a) = 0
  rw [deriv_monomial]
  simp

theorem deriv_X (u w : V) :
    deriv u (X w : S K) = if u = w then 1 else 0 := by
  unfold MvPowerSeries.X
  rw [deriv_monomial]
  by_cases h : u = w
  · subst w
    simp [MvPowerSeries.monomial_zero_one]
  · simp [Finsupp.single_le_iff, h]

theorem deriv_X_left (u w : V) (f : S K) :
    deriv u (X w * f) = (if u = w then f else 0) + X w * deriv u f := by
  ext n
  unfold MvPowerSeries.X
  rw [coeff_deriv, map_add, MvPowerSeries.coeff_monomial_mul,
    MvPowerSeries.coeff_monomial_mul]
  by_cases h : Finsupp.single w 1 ≤ n
  · have le' : Finsupp.single w 1 ≤ n + Finsupp.single u 1 := h.trans le_self_add
    have he : n + Finsupp.single u 1 - Finsupp.single w 1 =
        (n - Finsupp.single w 1) + Finsupp.single u 1 := by
      rw [tsub_eq_iff_eq_add_of_le le', add_right_comm, (tsub_add_cancel_iff_le.mpr h)]
    rw [if_pos le', if_pos h, one_mul, one_mul, he, coeff_deriv]
    by_cases huv : u = w
    · subst w
      rw [if_pos rfl, Finsupp.tsub_apply, Finsupp.single_eq_same,
        Nat.sub_add_cancel (Finsupp.single_le_iff.mp h), (tsub_add_cancel_iff_le.mpr h),
        Nat.cast_add, Nat.cast_one]
      ring
    · simp [huv, Finsupp.tsub_apply]
  · rw [if_neg h, add_zero]
    by_cases huv : u = w
    · subst w
      have hz : n u = 0 := by
        rw [Finsupp.single_le_iff] at h; omega
      rw [if_pos rfl, if_pos le_add_self, add_tsub_cancel_right, hz]
      simp
    · have h' : ¬ Finsupp.single w 1 ≤ n + Finsupp.single u 1 := by
        simpa [Finsupp.single_le_iff, Finsupp.single_apply, huv] using h
      simp [h', huv]

theorem monomial_factor (i : Ix) (a : K) :
    monomial (exponent i) a =
      X t^i.t * (X y^i.y * (X z^i.z * (X x^i.x * C a))) := by
  change monomial (exponent i) a =
      X t^i.t * (X y^i.y * (X z^i.z * (X x^i.x * monomial 0 a)))
  simp only [exponent, MvPowerSeries.X_pow_eq, MvPowerSeries.monomial_mul_monomial,
    one_mul, add_zero, add_assoc]

def HasProduct (u : V) (f : S K) : Prop :=
  ∀ g : S K, deriv u (f*g) = deriv u f * g + f * deriv u g

theorem product_C (u : V) (a : K) : HasProduct u (C a) := by
  intro g; rw [deriv_C, zero_mul, zero_add, deriv_scalar]

theorem product_X {u : V} {f : S K} (hf : HasProduct u f) (w : V) :
    HasProduct u (X w*f) := by
  intro g
  rw [mul_assoc, deriv_X_left, hf, deriv_X_left]
  split <;> ring

theorem product_pow {u : V} {f : S K} (hf : HasProduct u f) (w : V) (j : ℕ) :
    HasProduct u (X w^j*f) := by
  induction j with
  | zero => simpa using hf
  | succ j ih => rw [pow_succ', mul_assoc]; exact product_X ih w

theorem product_monomial (u : V) (m : Exp) (a : K) : HasProduct u (monomial m a) := by
  rw [← exponent_read m, monomial_factor]
  exact product_pow (product_pow (product_pow (product_pow (product_C u a) _ _) _ _) _ _) _ _

theorem product_add {u : V} {f g : S K} (hf : HasProduct u f) (hg : HasProduct u g) :
    HasProduct u (f + g) := by
  intro a; rw [add_mul, deriv_add, hf, hg, deriv_add]; ring

/-- The finite sum agreeing with f in the lower box through m. -/
def box (m : Exp) (f : S K) : S K :=
  ∑ p ∈ Finset.antidiagonal m, monomial p.1 (MvPowerSeries.coeff p.1 f)

theorem coeff_box (m : Exp) (f : S K) {n : Exp} (hn : n ≤ m) :
    MvPowerSeries.coeff n (box m f) = MvPowerSeries.coeff n f := by
  rw [box, map_sum, Finset.sum_eq_single (n,m-n), MvPowerSeries.coeff_monomial_same]
  · rintro ⟨a,b⟩ hab hne
    refine MvPowerSeries.coeff_monomial_ne ?_ _
    rintro rfl
    have he : n+b=m := Finset.mem_antidiagonal.mp hab
    apply hne
    rw [← he, add_tsub_cancel_left]
  · intro h
    exact (h (Finset.mem_antidiagonal.mpr (by
      exact (add_comm n _).trans (tsub_add_cancel_iff_le.mpr hn)))).elim

theorem product_box (u : V) (m : Exp) (f : S K) : HasProduct u (box m f) := by
  rw [box]
  generalize Finset.antidiagonal m = s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    simpa using product_C u (0 : K)
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact product_add (product_monomial u _ _) ih

theorem coeff_mul_congr {m : Exp} {f f' : S K} (g : S K)
    (h : ∀ i : Exp, i ≤ m → MvPowerSeries.coeff i f = MvPowerSeries.coeff i f') :
    MvPowerSeries.coeff m (f*g) = MvPowerSeries.coeff m (f'*g) := by
  rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  rintro ⟨i,j⟩ hij
  have he : i+j=m := Finset.mem_antidiagonal.mp hij
  rw [h i (by rw [← he]; exact le_self_add)]

theorem deriv_mul (u : V) (f g : S K) :
    deriv u (f*g) = deriv u f * g + f * deriv u g := by
  ext n
  let m := n + Finsupp.single u 1
  have he := congrArg (MvPowerSeries.coeff n) (product_box u m f g)
  have ht : n ≤ m := le_self_add
  rw [coeff_deriv, coeff_mul_congr g (fun _ hi => coeff_box m f hi), map_add,
      coeff_mul_congr (deriv u g) (fun _ hi => coeff_box m f (hi.trans ht))] at he
  rw [coeff_deriv, map_add, ← coeff_mul_congr (f := deriv u (box m f)) (f' := deriv u f) g]
  · exact he
  · intro i hi
    rw [coeff_deriv, coeff_deriv, coeff_box m f (add_le_add_right hi _)]


theorem fieldV_C (a : K) : fieldV (C a) = 0 := by simp [fieldV, deriv_C]

theorem fieldV_add (f g : S K) : fieldV (f+g) = fieldV f + fieldV g := by
  simp only [fieldV, deriv_add]; ring

theorem fieldV_mul (f g : S K) : fieldV (f*g) = fieldV f * g + f * fieldV g := by
  simp only [fieldV, deriv_mul]; ring

/-- A relative derivation into another algebra, with scalars explicitly specified. -/
structure Relative {A : Type*} [CommRing A] (π : S K →+* A) (D : S K → A) : Prop where
  add : ∀ f g, D (f+g) = D f + D g
  mul : ∀ f g, D (f*g) = D f * π g + π f * D g
  const : ∀ a : K, D (C a) = 0

variable {A : Type*} [CommRing A] {π : S K →+* A} {D : S K → A}

def Chain (π : S K →+* A) (D : S K → A) (f : S K) : Prop :=
  D f = D (X t) * π (deriv t f) + D (X y) * π (deriv y f) +
        D (X z) * π (deriv z f) + D (X x) * π (deriv x f)

namespace Relative
variable (h : Relative π D)
include h

theorem chain_C (a : K) : Chain π D (C a) := by
  simp [Chain, h.const, deriv_C]

omit h in
theorem chain_X (u : V) : Chain π D (X u) := by
  cases u <;> simp [Chain, deriv_X]

theorem chain_add {f g : S K} (hf : Chain π D f) (hg : Chain π D g) : Chain π D (f+g) := by
  unfold Chain at *
  rw [h.add, hf, hg]
  simp only [deriv_add, map_add]
  ring

theorem chain_mul {f g : S K} (hf : Chain π D f) (hg : Chain π D g) : Chain π D (f*g) := by
  unfold Chain at *
  rw [h.mul, hf, hg]
  simp only [deriv_mul, map_add, map_mul]
  ring

theorem chain_X_pow (u : V) (j : ℕ) : Chain π D (X u ^ j) := by
  induction j with
  | zero => simpa using h.chain_C 1
  | succ j ih => rw [pow_succ]; exact h.chain_mul ih (chain_X u)

theorem chain_native (p : Poly) : Chain π D (native p) := by
  induction p with
  | nil => simpa [native] using h.chain_C 0
  | cons q p ih =>
    rcases q with ⟨i,a⟩
    rw [native, monomial_factor]
    exact h.chain_add
      (h.chain_mul (h.chain_X_pow _ _) (h.chain_mul (h.chain_X_pow _ _)
        (h.chain_mul (h.chain_X_pow _ _) (h.chain_mul (h.chain_X_pow _ _) (h.chain_C _))))) ih

theorem chain_normal (k : ℕ) (p : Poly) : Chain π D (normal k p) :=
  h.chain_mul (h.chain_C _) (h.chain_native p)

end Relative
end HigherReconstruction.D5Contact.Formal

