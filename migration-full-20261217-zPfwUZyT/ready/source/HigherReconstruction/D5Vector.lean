import HigherReconstruction.D5Formal
import Mathlib.Tactic.FieldSimp

/-!
# Removing weight 21 but not weight 22 (label `d5:V`)

The field below is the actual vector field, on all multivariate formal
series. Its coefficients are encoded after multiplication by 8.
-/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal

open V
open MvPowerSeries (monomial C)

variable {K : Type*} [Field K]

theorem exponent_plus (i j : Ix) : exponent (plus i j) = exponent i + exponent j := by
  ext w; cases w <;> simp [plus, exponent]

theorem native_append (p q : Poly) :
    (native (p ++ q) : S K) = native p + native q := by
  induction p with
  | nil => simp [native]
  | cons h p ih =>
    rcases h with ⟨i,a⟩
    simp [native, ih, add_assoc]

theorem native_insert (i : Ix) (a : ℤ) (p : Poly) :
    (native (insert i a p) : S K) = monomial (exponent i) (a : K) + native p := by
  induction p with
  | nil => simp [native, insert]
  | cons h p ih =>
    rcases h with ⟨j,b⟩
    by_cases hij : i = j
    · subst j; simp [native, insert, add_assoc]
    · simp [native, insert, ih, hij, add_left_comm]

def collect : Poly → Poly
  | [] => []
  | (i,a) :: p => insert i a (collect p)

theorem native_collect (p : Poly) : (native (collect p) : S K) = native p := by
  induction p with
  | nil => rfl
  | cons q p ih =>
    rcases q with ⟨i,a⟩
    rw [collect, native_insert, ih, native]

theorem native_zero {p : Poly} (h : zeroTest (collect p) = true) : (native p : S K) = 0 := by
  rw [← native_collect]
  generalize collect p = q at h ⊢
  induction q with
  | nil => rfl
  | cons q p ih =>
    rcases q with ⟨i,a⟩
    simp [zeroTest] at h
    rw [native, h.1, ih (by simpa [zeroTest] using h.2)]
    simp

def shift (i : Ix) (a : ℤ) (p : Poly) : Poly :=
  p.map fun (j,b) => (plus i j, a*b)

theorem native_shift (i : Ix) (a : ℤ) (p : Poly) :
    (native (shift i a p) : S K) = monomial (exponent i) (a : K) * native p := by
  induction p with
  | nil => simp [native, shift]
  | cons q p ih =>
    rcases q with ⟨j,b⟩
    rw [show shift i a ((j,b) :: p) = (plus i j, a*b) :: shift i a p from rfl,
      native, ih, native, mul_add, MvPowerSeries.monomial_mul_monomial, exponent_plus, Int.cast_mul]

theorem native_scale (a : ℤ) (p : Poly) :
    (native (shift origin a p) : S K) = C (a : K) * native p := by
  rw [native_shift, (exponent_origin _).mpr rfl]
  rfl

def multiply (p q : Poly) : Poly := p.flatMap fun (i,a) => shift i a q

theorem native_multiply (p q : Poly) :
    (native (multiply p q) : S K) = native p * native q := by
  induction p with
  | nil => simp [native, multiply]
  | cons h p ih =>
    rcases h with ⟨i,a⟩
    rw [show multiply ((i,a) :: p) q = shift i a q ++ multiply p q from rfl,
      native_append, native_shift, ih, native, add_mul]

/-- A lower bound on weights can be read directly from sparse support. -/
def above (j : ℕ) (p : Poly) := p.all fun q => j ≤ weight q.1

theorem native_above {j : ℕ} {p : Poly} (hp : above j p = true) : (native p : S K) ∈ W j := by
  induction p with
  | nil => exact Ideal.zero_mem _
  | cons q p ih =>
    rcases q with ⟨i,a⟩
    simp [above] at hp
    rw [native]
    refine Ideal.add_mem _ ?_ (ih (by simpa [above] using hp.2))
    intro n hn
    have hne : n ≠ exponent i := by
      rintro rfl
      exact (not_lt_of_ge hp.1) (by simpa [wt] using hn)
    exact MvPowerSeries.coeff_monomial_ne hne _

theorem normal_above {j d : ℕ} {p : Poly} (hp : above j p = true) :
    (normal d p : S K) ∈ W j :=
  Ideal.mul_mem_left _ _ (native_above hp)

theorem W_mul {a b : ℕ} {f g : S K} (hf : f ∈ W a) (hg : g ∈ W b) :
    f*g ∈ W (a+b) := by
  intro n hn
  rw [MvPowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨m,k⟩ hk
  have he : m+k=n := Finset.mem_antidiagonal.mp hk
  rw [← he, wt_add] at hn
  by_cases h : wt m < a
  · exact mul_eq_zero_of_left (hf m h) _
  · exact mul_eq_zero_of_right _ (hg k (by omega))

theorem W_deriv {a : ℕ} (u : V) {f : S K} (hf : f ∈ W a) :
    deriv u f ∈ W (a - wt (Finsupp.single u 1)) := by
  intro n hn
  rw [coeff_deriv, hf _ (by rw [wt_add]; omega), mul_zero]

/-- 8V has components Z, 480t⁹, 62Y²t³−1212Yt⁷+6558t¹¹, 0. -/
def bt : Poly := [(⟨0,0,1,0⟩,1)]
def byy : Poly := [(⟨9,0,0,0⟩,480)]
def bz : Poly := [(⟨3,2,0,0⟩,62), (⟨7,1,0,0⟩,-1212), (⟨11,0,0,0⟩,6558)]

def eightV (p : Poly) : Poly :=
  multiply bt (partialD dt p) ++ multiply byy (partialD dy p) ++
    multiply bz (partialD dz p)

def fieldV (f : S K) : S K :=
  C (8 : K)⁻¹ * (native bt * deriv t f + native byy * deriv y f + native bz * deriv z f)

theorem fieldV_contact (f : S K) : fieldV f ∈ contactIdeal f := by
  apply Ideal.mul_mem_left
  have ht : deriv t f ∈ contactIdeal f := Ideal.subset_span (by simp)
  have hy : deriv y f ∈ contactIdeal f := Ideal.subset_span (by simp)
  have hz : deriv z f ∈ contactIdeal f := Ideal.subset_span (by simp)
  exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ ht)
    (Ideal.mul_mem_left _ _ hy)) (Ideal.mul_mem_left _ _ hz)

theorem fieldV_raises {a : ℕ} {f : S K} (hf : f ∈ W a) : fieldV f ∈ W (a+5) := by
  have handle : ∀ (u : V) (p : Poly), above (wt (Finsupp.single u 1) + 5) p = true →
      native p * deriv u f ∈ W (a+5) := by
    intro u p hp n hn
    exact W_mul (native_above hp) (W_deriv u hf) n (by omega)
  apply Ideal.mul_mem_left
  exact Ideal.add_mem _ (Ideal.add_mem _ (handle t bt (by simp [wt, readExp, weight]; decide +kernel))
    (handle y byy (by simp [wt, readExp, weight]; decide +kernel))) (handle z bz (by simp [wt, readExp, weight]; decide +kernel))

theorem fieldV_normal (d : ℕ) (p : Poly) :
    fieldV (normal d p : S K) =
      C (8 : K)⁻¹ * (C ((N : K)⁻¹ ^ d) * native (eightV p)) := by
  simp only [fieldV, normal, deriv_scalar, deriv_native, dir, eightV,
    native_append, native_multiply]
  ring

theorem fieldV_sub (f g : S K) : fieldV (f-g) = fieldV f - fieldV g := by
  have h (u : V) : deriv u (f-g) = deriv u f - deriv u g := by
    ext n; rw [coeff_deriv, map_sub, map_sub, coeff_deriv, coeff_deriv, mul_sub]
  simp only [fieldV, h]
  ring

def δ₂₁ : S K := normal 11 (homogeneous 21 delta)
def δ₂₂ : S K := normal 11 (homogeneous 22 delta)
def residual : S K := δ₂₂ - fieldV H₁

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem exact21 :
    zeroTest (collect
      (shift origin (N^3) (eightV initial) ++ shift origin (-8) (homogeneous 21 delta))) =
    true := by decide +kernel

def trimmed (p : Poly) := (collect p).filter (fun q => q.2 != 0)

theorem native_trimmed (p : Poly) : (native (trimmed p) : S K) = native p := by
  have hn (q : Poly) : (native (q.filter (fun z => z.2 != 0)) : S K) = native q := by
    induction q with
    | nil => rfl
    | cons q p ih =>
      rcases q with ⟨i,a⟩
      by_cases ha : a = 0 <;> simp [ha, native, ih]
  rw [trimmed, hn, native_collect]

theorem two_term_tail {p a b : Poly} {j d : ℕ}
    (h : above j (trimmed (p ++ shift origin (-1) a ++ shift origin (-1) b)) = true) :
    (normal d p : S K) - normal d a - normal d b ∈ W j := by
  have hg := native_above (K := K) h
  rw [native_trimmed, native_append, native_append, native_scale, native_scale] at hg
  simp only [Int.cast_neg, Int.cast_one, map_neg, map_one, neg_mul, one_mul] at hg
  simp only [normal, ← mul_sub]
  simp only [sub_eq_add_neg]
  exact Ideal.mul_mem_left _ _ hg

theorem H_tail : (H : S K) - Hstar - H₁ ∈ W 18 :=
  two_term_tail (p := equation) (a := initial) (b := nextPart) (d := 8) (by decide +kernel)

theorem δ_tail : (δ : S K) - δ₂₁ - δ₂₂ ∈ W 23 :=
  two_term_tail (p := delta) (a := homogeneous 21 delta) (b := homogeneous 22 delta)
    (d := 11) (by decide +kernel)

theorem residual_weight : (residual : S K) ∈ W 22 := by
  have ha : (H₁ : S K) ∈ W 17 :=
    normal_above (p := nextPart) (d := 8) (by decide +kernel)
  have hb : (δ₂₂ : S K) ∈ W 22 :=
    normal_above (p := homogeneous 22 delta) (d := 11) (by decide +kernel)
  exact Ideal.sub_mem _ hb (fieldV_raises ha)

variable [CharZero K]

theorem cancellation : fieldV (Hstar : S K) = δ₂₁ := by
  have he := native_zero (K := K) exact21
  rw [native_append, native_scale, native_scale] at he
  simp only [Int.cast_pow, Int.cast_neg, Int.cast_ofNat, map_neg, neg_mul, ← sub_eq_add_neg,
    sub_eq_zero] at he
  have hN : (N : K) ≠ 0 := by norm_num [N]
  have h8 : (8 : K) ≠ 0 := by norm_num
  have hs : (N : K)⁻¹ ^ 8 = (N : K)⁻¹ ^ 11 * (N : K)^3 := by field_simp
  rw [Hstar, fieldV_normal, hs, map_mul, mul_assoc, he, δ₂₁, normal,
    ← mul_assoc, ← map_mul, ← mul_assoc, ← map_mul]
  rw [show ((8 : K)⁻¹ * (N : K)⁻¹ ^ 11) * 8 = (N : K)⁻¹ ^ 11 by
    rw [mul_comm _ (8 : K), ← mul_assoc, mul_inv_cancel₀ h8, one_mul]]

theorem removed : (δ : S K) - fieldV H - residual ∈ W 23 := by
  have h := fieldV_raises (K := K) H_tail
  rw [fieldV_sub, fieldV_sub, cancellation] at h
  have he : (δ : S K) - fieldV H - residual =
      (δ - δ₂₁ - δ₂₂) - (fieldV H - δ₂₁ - fieldV H₁) := by
    unfold residual; ring
  rw [he]
  exact Ideal.sub_mem _ δ_tail h

theorem residual_not_mem : (residual : S K) ∉ contactIdeal H ⊔ W 23 := by
  intro h
  apply delta_not_mem (K := K)
  have h₁ := Ideal.add_mem _ (Ideal.mem_sup_right (S := contactIdeal H) (removed (K := K))) h
  have h₂ := Ideal.add_mem _ h₁ (Ideal.mem_sup_left (fieldV_contact H))
  simpa only [sub_add_cancel] using h₂

omit [CharZero K] in
/-- Reduction of the scalar comparisons of weights 17 and 22. -/
theorem scalar_zero {f : S K} {I : Ideal (S K)} (hf : f ∉ I)
    {a : K} (h : C a * f ∈ I) : a = 0 := by
  by_contra ha
  have hh := I.mul_mem_left (C a⁻¹) h
  rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul] at hh
  exact hf hh

theorem rescaling_trivial {a : K} (h : C (a - 1) * H₁ ∈ contactIdeal Hstar) :
    a = 1 := sub_eq_zero.mp (scalar_zero h1_not_mem h)

theorem parameters_equal {c c' : K}
    (h : C (c' - c) * residual ∈ contactIdeal H ⊔ W 23) :
    c = c' := (sub_eq_zero.mp (scalar_zero residual_not_mem h)).symm

end HigherReconstruction.D5Contact.Formal
