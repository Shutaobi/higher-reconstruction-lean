import HigherReconstruction.D5SingularSection
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Polynomial.Derivative

/-! The actual D5 repeated-root and generic point calculation.
Source-only recovery of the checked proof after a cloud disk loss. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.GenericDoubleRoot

variable {K : Type*} [Field K] [CharZero K]
open Singular
open PowerSeries (coeff constantCoeff)
abbrev Base (K : Type*) [Field K] := PowerSeries K
abbrev Generic (K : Type*) [Field K] := FractionRing (Base K)

omit [CharZero K] in
theorem root_sq_coeff (c : K) (a b d e f : ℤ) :
    PowerSeries.coeff 4
      ((rootCore PowerSeries.C PowerSeries.X c a b d e f : Base K)^2) = (a:K)^2 := by
  unfold rootCore
  rw [mul_pow, ← pow_mul, show (2:ℕ)*2=4 by rfl]
  have h (p : Base K) : PowerSeries.coeff 4 (PowerSeries.X^4*p) = PowerSeries.coeff 0 p := by
    simpa using PowerSeries.coeff_X_pow_mul p 4 0
  rw [h]
  simp [arcCore]

omit [CharZero K] in
theorem root_sq_ne_zero (c : K) (a b d e f : ℤ) (ha : (a:K) ≠ 0) :
    (rootCore PowerSeries.C PowerSeries.X c a b d e f : Base K)^2 ≠ 0 := by
  intro h
  have h4 := congrArg (PowerSeries.coeff 4) h
  rw [map_zero,root_sq_coeff] at h4
  exact pow_ne_zero 2 ha h4

omit [CharZero K] in
theorem root_sq_ne (c : K) (a b d e f a' b' d' e' f' : ℤ)
    (ha : (a:K)^2 ≠ (a':K)^2) :
    (rootCore PowerSeries.C PowerSeries.X c a b d e f : Base K)^2 ≠
      (rootCore PowerSeries.C PowerSeries.X c a' b' d' e' f')^2 := by
  intro h
  apply ha
  have h4 := congrArg (PowerSeries.coeff 4) h
  rw [root_sq_coeff,root_sq_coeff] at h4
  exact h4

def sq (r : Base K) : Generic K := algebraMap (Base K) (Generic K) (r^2)

def A (c : K) : Generic K := sq (b1 PowerSeries.C PowerSeries.X c)
def B (c : K) : Generic K := sq (b3 PowerSeries.C PowerSeries.X c)
def D (c : K) : Generic K := sq (b4 PowerSeries.C PowerSeries.X c)
def E (c : K) : Generic K := sq (b5 PowerSeries.C PowerSeries.X c)

omit [CharZero K] in
theorem map_sq_ne {a b : Base K} (h : a^2 ≠ b^2) : sq a ≠ sq b :=
  fun e => h (IsFractionRing.injective (Base K) (Generic K) e)

omit [CharZero K] in
theorem A_ne (c : K) : A c ≠ 0 := by
  intro h
  apply root_sq_ne_zero c 1 (-1) 2 3 4 (by norm_num)
  apply IsFractionRing.injective (Base K) (Generic K)
  simpa only [map_zero] using h

theorem roots_distinct (c : K) :
    A c ≠ B c ∧ A c ≠ D c ∧ A c ≠ E c ∧ B c ≠ D c ∧ B c ≠ E c ∧ D c ≠ E c := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> apply map_sq_ne <;> apply root_sq_ne <;> norm_num

theorem second_sq (c : K) : sq (b2 PowerSeries.C PowerSeries.X c) = A c := by
  simp [sq,A,b2_neg]

section Abstract
variable {L : Type*} [Field L]
open Polynomial (X C)

def shape (a b d e : L) : Polynomial L :=
  (X-C a)^2*(X-C b)*(X-C d)*(X-C e)

theorem shape_value (a b d e r : L) :
    (shape a b d e).eval r = (r-a)^2*(r-b)*(r-d)*(r-e) := by simp [shape]

theorem shape_root_or {a b d e r : L}
    (h : (shape a b d e).eval r = 0) :
    r=a ∨ r=b ∨ r=d ∨ r=e := by
  simpa [shape_value,sub_eq_zero,or_assoc] using h

theorem shape_deriv_at_a (a b d e : L) : (shape a b d e).derivative.eval a = 0 := by
  simp [shape,Polynomial.derivative_mul,Polynomial.derivative_pow,Polynomial.derivative_sub]

theorem shape_deriv_at_b (a b d e : L) :
    (shape a b d e).derivative.eval b = (b-a)^2*(b-d)*(b-e) := by
  simp [shape,Polynomial.derivative_mul,Polynomial.derivative_pow,Polynomial.derivative_sub]

theorem shape_deriv_at_d (a b d e : L) :
    (shape a b d e).derivative.eval d = (d-a)^2*(d-b)*(d-e) := by
  simp [shape,Polynomial.derivative_mul,Polynomial.derivative_pow,Polynomial.derivative_sub]

theorem shape_deriv_at_e (a b d e : L) :
    (shape a b d e).derivative.eval e = (e-a)^2*(e-b)*(e-d) := by
  simp [shape,Polynomial.derivative_mul,Polynomial.derivative_pow,Polynomial.derivative_sub]

theorem shape_double_only {a b d e r : L}
    (ab : a≠b) (ad : a≠d) (ae : a≠e) (bd : b≠d) (be : b≠e) (de : d≠e) :
    ((shape a b d e).eval r = 0 ∧ (shape a b d e).derivative.eval r = 0) ↔ r = a := by
  constructor
  · rintro ⟨h,h'⟩
    rcases shape_root_or h with hr | hr | hr | hr
    · exact hr
    · cases hr
      rw [shape_deriv_at_b] at h'
      exact False.elim ((mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr ab.symm))
        (sub_ne_zero.mpr bd)) (sub_ne_zero.mpr be)) h')
    · cases hr
      rw [shape_deriv_at_d] at h'
      exact False.elim ((mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr ad.symm))
        (sub_ne_zero.mpr bd.symm)) (sub_ne_zero.mpr de)) h')
    · cases hr
      rw [shape_deriv_at_e] at h'
      exact False.elim ((mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr ae.symm))
        (sub_ne_zero.mpr be.symm)) (sub_ne_zero.mpr de.symm)) h')
  · rintro rfl
    exact ⟨by simp [shape_value], shape_deriv_at_a _ _ _ _⟩

end Abstract

def genericF (c : K) : Polynomial (Generic K) :=
  (Polynomial.X-Polynomial.C (sq (b1 PowerSeries.C PowerSeries.X c)))*
  (Polynomial.X-Polynomial.C (sq (b2 PowerSeries.C PowerSeries.X c)))*
  (Polynomial.X-Polynomial.C (sq (b3 PowerSeries.C PowerSeries.X c)))*
  (Polynomial.X-Polynomial.C (sq (b4 PowerSeries.C PowerSeries.X c)))*
  (Polynomial.X-Polynomial.C (sq (b5 PowerSeries.C PowerSeries.X c)))

theorem genericF_eq (c : K) : genericF c = shape (A c) (B c) (D c) (E c) := by
  rw [genericF,second_sq,shape,pow_two]
  rfl

theorem generic_double_only (c : K) (y : Generic K) :
    ((genericF c).eval y = 0 ∧ (genericF c).derivative.eval y = 0) ↔ y=A c := by
  rw [genericF_eq]
  obtain ⟨ab,ad,ae,bd,be,de⟩ := roots_distinct c
  exact shape_double_only ab ad ae bd be de

def gRoot (c : K) (a b d e f : ℤ) : Generic K :=
  algebraMap (Base K) (Generic K) (rootCore PowerSeries.C PowerSeries.X c a b d e f)

def genericP (c : K) : Generic K :=
  gRoot c 1 (-1) 2 3 4 * gRoot c (-1) 1 2 3 4 * gRoot c 2 1 (-1) 3 4 *
    gRoot c 3 1 (-1) 2 4 * gRoot c 4 1 (-1) 2 3

omit [CharZero K] in
theorem gRoot_ne_zero (c : K) (a b d e f : ℤ) (ha : (a:K) ≠ 0) :
    gRoot c a b d e f ≠ 0 := by
  intro h
  have h' : (rootCore PowerSeries.C PowerSeries.X c a b d e f : Base K) = 0 :=
    IsFractionRing.injective (Base K) (Generic K) (by simpa [gRoot] using h)
  apply root_sq_ne_zero c a b d e f ha
  simp [h']

theorem P_ne_zero (c : K) : genericP c ≠ 0 := by
  unfold genericP
  repeat' apply mul_ne_zero
  all_goals (apply gRoot_ne_zero; norm_num)

def genericG (c : K) : Polynomial (Generic K) := (genericF c).divX

omit [CharZero K] in
theorem genericF_constant (c : K) : (genericF c).coeff 0 = -(genericP c)^2 := by
  have h : (genericF c).eval 0 = -(genericP c)^2 := by
    simp only [genericF,genericP,sq,gRoot,b1,b2,b3,b4,b5,Polynomial.eval_mul,
      Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_pow,Polynomial.eval_C,zero_sub,map_pow]
    ring
  rwa [Polynomial.coeff_zero_eq_eval_zero]

omit [CharZero K] in
theorem evaluate_G (c : K) (y : Generic K) :
    y*(genericG c).eval y - (genericP c)^2 = (genericF c).eval y := by
  have h := congrArg (Polynomial.eval y) (Polynomial.X_mul_divX_add (genericF c))
  simpa [genericG, genericF_constant, sub_eq_add_neg] using h

omit [CharZero K] in
theorem evaluate_dG (c : K) (y : Generic K) :
    (genericG c).eval y + y*(genericG c).derivative.eval y =
      (genericF c).derivative.eval y := by
  have h : (Polynomial.X * genericG c + Polynomial.C ((genericF c).coeff 0)).derivative =
      (genericF c).derivative :=
    congrArg Polynomial.derivative (Polynomial.X_mul_divX_add (genericF c))
  rw [Polynomial.derivative_add,Polynomial.derivative_mul,Polynomial.derivative_X,
    one_mul,Polynomial.derivative_C,add_zero] at h
  simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X] using
    congrArg (Polynomial.eval y) h

theorem generic_point_unique (c : K) (x y z : Generic K)
    (h : x^2 + y*z^2 + 2*(genericP c)*z + (genericG c).eval y = 0)
    (hx : 2*x = 0) (hy : z^2 + (genericG c).derivative.eval y = 0)
    (hz : y*z+genericP c=0) :
    x=0 ∧ y=A c ∧ z = -(genericP c)/A c := by
  have ht : (2 : Generic K) ≠ 0 := by
    intro e
    have e' : algebraMap (Base K) (Generic K) 2 = algebraMap (Base K) (Generic K) 0 := by
      simpa only [map_ofNat,map_zero] using e
    have e'' := congrArg PowerSeries.constantCoeff (IsFractionRing.injective _ _ e')
    have h2 : (2:K) = 0 := by simpa only [map_ofNat,map_zero] using e''
    exact (by norm_num : (2:K) ≠ 0) h2
  have hx' := (mul_eq_zero.mp hx).resolve_left ht
  have hy' : y ≠ 0 := by
    intro e
    apply P_ne_zero c
    simpa [e] using hz
  have hF : (genericF c).eval y = 0 := by
    simp only [hx', zero_pow (by decide : (2:ℕ)≠0), zero_add] at h
    linear_combination -(evaluate_G c y) + y*h - (y*z+genericP c)*hz
  have hF' : (genericF c).derivative.eval y = 0 := by
    simp only [hx', zero_pow (by decide : (2:ℕ)≠0), zero_add] at h
    linear_combination -(evaluate_dG c y) + h + y*hy - 2*z*hz
  have eY := (generic_double_only c y).mp ⟨hF,hF'⟩
  refine ⟨hx',eY,?_⟩
  rw [←eY]
  apply (eq_div_iff hy').mpr
  rw [mul_comm z]
  exact eq_neg_of_add_eq_zero_left hz

theorem generic_point_exists (c : K) :
    let y := A c
    let z := -(genericP c) / y
    y*z^2 + 2*(genericP c)*z + (genericG c).eval y = 0 ∧
      z^2+(genericG c).derivative.eval y=0 ∧ y*z+genericP c=0 := by
  let y := A c
  let z := -(genericP c)/y
  have hn : y ≠ 0 := A_ne c
  have hF' := (generic_double_only c y).mpr rfl
  have hZ : y*z+genericP c=0 := by
    change y * (-(genericP c)/y) + genericP c = 0
    rw [← mul_div_assoc, mul_comm y, mul_div_cancel_right₀ _ hn, neg_add_cancel]
  have eqG := evaluate_G c y
  rw [hF'.1] at eqG
  have eG : y*(y*z^2+2*(genericP c)*z+(genericG c).eval y)=0 := by
    linear_combination eqG + (y*z+genericP c)*hZ
  have hG := (mul_eq_zero.mp eG).resolve_left hn
  have eqdG := evaluate_dG c y
  rw [hF'.2] at eqdG
  have edG : y*(z^2+(genericG c).derivative.eval y)=0 := by
    linear_combination eqdG - hG + 2*z*hZ
  exact ⟨hG,(mul_eq_zero.mp edG).resolve_left hn,hZ⟩

end HigherReconstruction.D5Contact.Formal.GenericDoubleRoot
#print axioms HigherReconstruction.D5Contact.Formal.GenericDoubleRoot.root_sq_coeff
#print axioms HigherReconstruction.D5Contact.Formal.GenericDoubleRoot.roots_distinct
#print axioms HigherReconstruction.D5Contact.Formal.GenericDoubleRoot.A_ne
#print axioms HigherReconstruction.D5Contact.Formal.GenericDoubleRoot.generic_double_only
#print axioms HigherReconstruction.D5Contact.Formal.GenericDoubleRoot.generic_point_unique
#print axioms HigherReconstruction.D5Contact.Formal.GenericDoubleRoot.generic_point_exists
