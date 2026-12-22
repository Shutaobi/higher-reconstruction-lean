import HigherReconstruction.HRFormsOnePolynomialRead31
import HigherReconstruction.HRFormsExterior
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! Genuine polynomial interval descent back to the original Forms k 1.
The square-zero slot is sent to the literal differential of t₀. -/

noncomputable section
namespace HigherReconstruction.HRForms
open Polynomial
variable (k : Type) [Field k]

local instance polynomialIntervalLiftAlgebra31 : Algebra k (PolynomialIntervalForms31 k) :=
  TrivSqZeroExt.algebra' k (Polynomial k) (Polynomial k) (Polynomial k)

def formsOneEven31 : Polynomial k →ₐ[k] Forms k 1 :=
  Polynomial.aeval (x k (0 : Fin 2) false)

theorem formsOneEven_X31 : formsOneEven31 k Polynomial.X = x k (0 : Fin 2) false :=
  Polynomial.aeval_X _

theorem formsOneEven_commutes_dt31 (p : Polynomial k) :
    Commute (formsOneEven31 k p) (x k (0 : Fin 2) true) := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add]
    exact hf.add_left hg
  | monomial n a =>
    change Commute (Polynomial.aeval (x k (0 : Fin 2) false) (Polynomial.monomial n a))
      (x k (0 : Fin 2) true)
    rw [Polynomial.aeval_monomial]
    have hdt : Commute (x k (0 : Fin 2) false) (x k (0 : Fin 2) true) :=
      td (0 : Fin 2) 0
    exact (Algebra.commute_algebraMap_left a _).mul_left (hdt.pow_left n)

theorem formsOneDT_square31 [CharZero k] :
    x k (0 : Fin 2) true * x k (0 : Fin 2) true = 0 :=
  (Hom.form (k:=k) (n:=1) (0 : Fin 2)).odd_square (by decide)

def formsOneOdd31 : Polynomial k →ₗ[k] Forms k 1 where
  toFun p := formsOneEven31 k p * x k (0 : Fin 2) true
  map_add' p q := by rw [map_add,add_mul]
  map_smul' a p := by rw [map_smul,smul_mul_assoc]

theorem formsOneOdd_apply31 (p : Polynomial k) :
    formsOneOdd31 k p = formsOneEven31 k p * x k (0 : Fin 2) true :=
  rfl

theorem formsOneOdd_mul_zero31 [CharZero k] (p q : Polynomial k) :
    formsOneOdd31 k p * formsOneOdd31 k q = 0 := by
  let dt := x k (0 : Fin 2) true
  let P := formsOneEven31 k p
  let Q := formsOneEven31 k q
  change (P * dt) * (Q * dt) = 0
  calc
    _ = P * ((dt * Q) * dt) := by rw [mul_assoc, mul_assoc dt]
    _ = P * (Q * (dt * dt)) := by
      rw [← (formsOneEven_commutes_dt31 k q).eq, mul_assoc]
    _ = 0 := by rw [formsOneDT_square31, mul_zero, mul_zero]

def formsOnePolynomialLift31 [CharZero k] : PolynomialIntervalForms31 k →ₐ[k] Forms k 1 :=
  TrivSqZeroExt.lift (formsOneEven31 k) (formsOneOdd31 k) (formsOneOdd_mul_zero31 k)
    (fun a p => by
      change formsOneOdd31 k (a*p) = formsOneEven31 k a * formsOneOdd31 k p
      rw [formsOneOdd_apply31, map_mul, mul_assoc, formsOneOdd_apply31])
    (fun a p => by
      first
      | change formsOneOdd31 k (p*a) = formsOneOdd31 k p * formsOneEven31 k a
      | change formsOneOdd31 k (a*p) = formsOneOdd31 k p * formsOneEven31 k a
        rw [mul_comm a p]
      rw [formsOneOdd_apply31, map_mul, mul_assoc, formsOneOdd_apply31, mul_assoc,
        (formsOneEven_commutes_dt31 k a).eq])

theorem formsOnePolynomialLift_inl31 [CharZero k] (p : Polynomial k) :
    formsOnePolynomialLift31 k (TrivSqZeroExt.inl p) = formsOneEven31 k p :=
  TrivSqZeroExt.lift_apply_inl _ _ _ _ _ p

theorem formsOnePolynomialLift_inr31 [CharZero k] (p : Polynomial k) :
    formsOnePolynomialLift31 k (TrivSqZeroExt.inr p) = formsOneOdd31 k p :=
  TrivSqZeroExt.lift_apply_inr _ _ _ _ _ p

#print axioms formsOneEven_commutes_dt31
#print axioms formsOneDT_square31
#print axioms formsOnePolynomialLift_inl31
#print axioms formsOnePolynomialLift_inr31
end HigherReconstruction.HRForms
end
