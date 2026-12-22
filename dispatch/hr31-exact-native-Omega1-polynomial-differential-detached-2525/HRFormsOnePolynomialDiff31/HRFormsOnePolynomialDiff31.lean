import HigherReconstruction.HRFormsOnePolynomialEquiv31
import Mathlib.Algebra.Polynomial.Derivative

/-! The actual Ω₁ differential corresponds to ordinary polynomial
derivation into its dt₀ slot, and kills every dt₀ polynomial.
The calculation uses the already chosen inverse, not another model. -/

noncomputable section
namespace HigherReconstruction.HRForms
open Polynomial
variable (k : Type) [Field k]

local instance polynomialIntervalDifferentialAlgebra31 : Algebra k (PolynomialIntervalForms31 k) :=
  TrivSqZeroExt.algebra' k (Polynomial k) (Polynomial k)

theorem formsOneEven_C31 (a : k) :
    formsOneEven31 k (Polynomial.C a) = algebraMap k (Forms k 1) a :=
  Polynomial.aeval_C _ _

theorem formsOneEven_parity_Xpow31 (n : ℕ) :
    parity k 1 (formsOneEven31 k ((Polynomial.X : Polynomial k)^n)) =
      formsOneEven31 k ((Polynomial.X : Polynomial k)^n) := by
  induction n with
  | zero =>
    simpa only [pow_zero,map_one] using (parity_c (k:=k) (n:=1) (1:k))
  | succ n ih =>
    rw [pow_succ,map_mul,parity_mul,ih,formsOneEven_X31,parity_t]

theorem formsOneEven_parity31 (p : Polynomial k) :
    parity k 1 (formsOneEven31 k p) = formsOneEven31 k p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,hp,hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,parity_mul,formsOneEven_C31,
      parity_c,formsOneEven_parity_Xpow31]

theorem formsOneEven_mul_odd31 (p q : Polynomial k) :
    formsOneEven31 k p * formsOneOdd31 k q = formsOneOdd31 k (p*q) := by
  simp only [formsOneOdd_apply31,map_mul,mul_assoc]

theorem formsOneOdd_mul_even31 (p q : Polynomial k) :
    formsOneOdd31 k p * formsOneEven31 k q = formsOneOdd31 k (p*q) := by
  let dt := x k (0 : Fin 2) true
  calc
    _ = formsOneEven31 k p * (dt * formsOneEven31 k q) := by
      rw [formsOneOdd_apply31,mul_assoc]
    _ = formsOneEven31 k p * (formsOneEven31 k q * dt) :=
      congrArg (fun z : Forms k 1 => formsOneEven31 k p * z)
        (formsOneEven_commutes_dt31 k q).eq.symm
    _ = _ := formsOneEven_mul_odd31 k p q

theorem formsOneEven_d_Xpow31 (n : ℕ) :
    d k 1 (formsOneEven31 k ((Polynomial.X : Polynomial k)^n)) =
      formsOneOdd31 k (Polynomial.derivative ((Polynomial.X : Polynomial k)^n)) := by
  induction n with
  | zero =>
    simpa only [pow_zero,map_one,Polynomial.derivative_one,map_zero] using (d_c (k:=k) (n:=1) (1:k))
  | succ n ih =>
    let p : Polynomial k := Polynomial.X ^ n
    have h : Polynomial.derivative (p*Polynomial.X) = Polynomial.derivative p * Polynomial.X + p := by
      rw [Polynomial.derivative_mul,Polynomial.derivative_X,mul_one]
    rw [pow_succ]
    change d k 1 (formsOneEven31 k (p*Polynomial.X)) =
      formsOneOdd31 k (Polynomial.derivative (p*Polynomial.X))
    rw [h,map_add,map_mul,d_mul,formsOneEven_parity31,
      (show d k 1 (formsOneEven31 k p) = formsOneOdd31 k (Polynomial.derivative p) from ih),
      ← formsOneOdd_mul_even31]
    rw [formsOneEven_X31,d_t]
    exact rfl

theorem formsOneEven_d31 (p : Polynomial k) :
    d k 1 (formsOneEven31 k p) = formsOneOdd31 k (Polynomial.derivative p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    let q : Polynomial k := Polynomial.X ^ n
    change d k 1 (formsOneEven31 k (Polynomial.C a*q)) =
      formsOneOdd31 k (Polynomial.derivative (Polynomial.C a*q))
    have h : Polynomial.derivative (Polynomial.C a*q) = Polynomial.C a * Polynomial.derivative q := by
      rw [Polynomial.derivative_mul,Polynomial.derivative_C,zero_mul,zero_add]
    have hc : d k 1 (formsOneEven31 k (Polynomial.C a)) = 0 := by
      rw [formsOneEven_C31,d_c]
    rw [h,map_mul,d_mul,hc,zero_mul,zero_add,formsOneEven_parity31,
      (show d k 1 (formsOneEven31 k q) = formsOneOdd31 k (Polynomial.derivative q) from
        formsOneEven_d_Xpow31 k n),formsOneEven_mul_odd31]

theorem formsOneOdd_d31 [CharZero k] (p : Polynomial k) : d k 1 (formsOneOdd31 k p) = 0 := by
  rw [formsOneOdd_apply31,d_mul,formsOneEven_d31,d_dt,mul_zero,add_zero,
    formsOneOdd_apply31,mul_assoc,formsOneDT_square31,mul_zero]

theorem formsOnePolynomialLift_d31 [CharZero k] (z : PolynomialIntervalForms31 k) :
    d k 1 (formsOnePolynomialLift31 k z) = formsOneOdd31 k (Polynomial.derivative z.fst) := by
  have hz : formsOnePolynomialLift31 k z = formsOneEven31 k z.fst + formsOneOdd31 k z.snd :=
    TrivSqZeroExt.lift_def _ _ _ _ _ z
  rw [hz,map_add,formsOneEven_d31,formsOneOdd_d31,add_zero]

theorem formsOnePolynomialRead_d31 [CharZero k] (a : Forms k 1) :
    formsOnePolynomialRead31 k (d k 1 a) =
      TrivSqZeroExt.inr (Polynomial.derivative (formsOnePolynomialRead31 k a).fst) := by
  let z := formsOnePolynomialRead31 k a
  have hz : formsOnePolynomialLift31 k z = a := formsOnePolynomial_liftRead31 k a
  calc
    _ = formsOnePolynomialRead31 k (d k 1 (formsOnePolynomialLift31 k z)) :=
      congrArg (fun a : Forms k 1 => formsOnePolynomialRead31 k (d k 1 a)) hz.symm
    _ = formsOnePolynomialRead31 k (formsOneOdd31 k (Polynomial.derivative z.fst)) :=
      congrArg (formsOnePolynomialRead31 k) (formsOnePolynomialLift_d31 k z)
    _ = _ := formsOnePolynomialRead_odd31 k (Polynomial.derivative z.fst)

#print axioms formsOneEven_d31
#print axioms formsOneOdd_d31
#print axioms formsOnePolynomialLift_d31
#print axioms formsOnePolynomialRead_d31
end HigherReconstruction.HRForms
end
