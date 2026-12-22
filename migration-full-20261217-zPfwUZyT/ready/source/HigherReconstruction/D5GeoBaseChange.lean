import HigherReconstruction.D5GenericDoubleRoot

/-!
# §8, 3374–3388: arbitrary base extension of the generic surface

The extension is an arbitrary field with a specified embedding of
Frac(K[[t]]), not just the rational points of the original field.
The polynomial used for the constant term is the literal image of
the already defined divX polynomial.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

open GenericDoubleRoot
variable {K : Type*} [Field K] [CharZero K] {L : Type*} [Field L]

open Polynomial (C X)
variable (σ : Generic K →+* L) (c : K)

def G : Polynomial L := (genericG c).map σ

def equation (x y z : L) : L :=
  x^2 + y*z^2 + 2*σ (genericP c)*z + (G σ c).eval y

def critical (x y z : L) : Prop :=
  equation σ c x y z = 0 ∧ 2*x = 0 ∧ z^2 + (G σ c).derivative.eval y = 0 ∧
    2*(y*z + σ (genericP c)) = 0

include σ in
theorem two_ne : (2:L) ≠ 0 := by
  intro h
  have h' : (2 : Generic K) = 0 := σ.injective (by simpa only [map_ofNat,map_zero] using h)
  have e : (2 : Base K) = 0 := IsFractionRing.injective (Base K) (Generic K)
    (by simpa only [map_ofNat,map_zero] using h')
  have u := congrArg PowerSeries.constantCoeff e
  simp only [map_ofNat,map_zero] at u
  exact (by norm_num : (2:K) ≠ 0) u

omit [CharZero K] in
theorem polynomial_identity :
    X * G σ c + C (-(σ (genericP c))^2) = (genericF c).map σ := by
  have h := congrArg (Polynomial.map σ) (Polynomial.X_mul_divX_add (genericF c))
  rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_X,Polynomial.map_C,
    genericF_constant,map_neg,map_pow] at h
  exact h

theorem image_shape :
    (genericF c).map σ = GenericDoubleRoot.shape (σ (A c)) (σ (B c)) (σ (D c)) (σ (E c)) := by
  simp [genericF_eq,GenericDoubleRoot.shape]

theorem double (y : L) :
    (((genericF c).map σ).eval y = 0 ∧ ((genericF c).map σ).derivative.eval y = 0) ↔
      y = σ (A c) := by
  obtain ⟨ab,ad,ae,bd,be,de⟩ := roots_distinct c
  rw [image_shape]
  exact shape_double_only (σ.injective.ne ab) (σ.injective.ne ad) (σ.injective.ne ae)
    (σ.injective.ne bd) (σ.injective.ne be) (σ.injective.ne de)

omit [CharZero K] in
theorem eval_G (y : L) :
    y*(G σ c).eval y - (σ (genericP c))^2 = ((genericF c).map σ).eval y := by
  rw [← polynomial_identity]
  simp [sub_eq_add_neg]

omit [CharZero K] in
theorem eval_dG (y : L) :
    (G σ c).eval y + y*(G σ c).derivative.eval y = ((genericF c).map σ).derivative.eval y := by
  rw [← polynomial_identity,Polynomial.derivative_add,Polynomial.derivative_mul,
    Polynomial.derivative_X,Polynomial.derivative_C]
  simp

omit [CharZero K] in
theorem square (x y z : L) :
    y * equation σ c x y z =
      y*x^2 + (y*z+σ (genericP c))^2 + ((genericF c).map σ).eval y := by
  rw [← eval_G,equation]
  ring

omit [CharZero K] in
theorem derivative (x y z : L) :
    ((genericF c).map σ).derivative.eval y =
    equation σ c x y z - x^2 + y*(z^2+(G σ c).derivative.eval y) - 2*z*(y*z+σ (genericP c)) := by
  rw [← eval_dG,equation]
  ring


end HigherReconstruction.D5Contact.Formal.Geometry
