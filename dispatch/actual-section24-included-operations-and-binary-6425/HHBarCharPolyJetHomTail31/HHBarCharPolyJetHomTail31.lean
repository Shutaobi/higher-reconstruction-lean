import HigherReconstruction.HHBarCharPolynomialModuleJetDivision31
import HigherReconstruction.HHBarCharPrismPrincipalJetTerms31
import HigherReconstruction.HHBarCharPolyQuasi

/-! The X^N tail returns to the same original oriented polynomial Hom.
Its actual quotient class is read by the canonical low remainder. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.Omission

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
  CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalWeights DiagonalCurved
  DiagonalRect DiagonalExterior ExteriorFiniteBasis DiagonalMixed DiagonalScalar DiagonalTower
  DiagonalOrdinary DiagonalRegularCoefficients Polys
open HigherReconstruction.Characteristic.DiagonalBar.Prism

universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T : Finset I}
variable (M : Omission T b) (S : Finset I) (h : S ⊆ T) (i j : Bool) (n : ℤ)

def originalPolyHomCoeffEquiv31 :
    PolynomialModule k (space k S n) ≃ₗ[_root_.Polynomial k] (M.morphisms i j S h).X n := by
  letI : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  exact identify k S n

def originalPolyHomXPowTail31 (N : ℕ) (x : (M.morphisms i j S h).X n) :
    (M.morphisms i j S h).X n :=
  let e := M.originalPolyHomCoeffEquiv31 S h i j n
  e (polynomialModule_XPow_tail31 (e.symm x) N)

theorem originalPolyHomXPowTail_coeff31 (r N : ℕ) (x : (M.morphisms i j S h).X n) :
    (M.originalPolyHomCoeffEquiv31 S h i j n).symm (M.originalPolyHomXPowTail31 S h i j n N x) r =
      (M.originalPolyHomCoeffEquiv31 S h i j n).symm x (r + N) := by
  let e := M.originalPolyHomCoeffEquiv31 S h i j n
  change e.symm (e (polynomialModule_XPow_tail31 (e.symm x) N)) r = e.symm x (r + N)
  rw [e.symm_apply_apply, polynomialModule_XPow_tail_apply31]

theorem originalPolyHomXPowRemainder_coeff31 (r N : ℕ) (x : (M.morphisms i j S h).X n) :
    (M.originalPolyHomCoeffEquiv31 S h i j n).symm
      (x - (_root_.Polynomial.X : _root_.Polynomial k)^N • M.originalPolyHomXPowTail31 S h i j n N x) r =
      if r < N then (M.originalPolyHomCoeffEquiv31 S h i j n).symm x r else 0 := by
  let e := M.originalPolyHomCoeffEquiv31 S h i j n
  change e.symm (x - (_root_.Polynomial.X : _root_.Polynomial k)^N •
    e (polynomialModule_XPow_tail31 (e.symm x) N)) r = if r < N then e.symm x r else 0
  rw [map_sub e.symm, map_smul e.symm, e.symm_apply_apply]
  exact polynomialModule_XPow_remainder_coeff31 (e.symm x) r N

theorem originalPolyHomXPowRemainder_reduction31 (N : ℕ) (x : (M.morphisms i j S h).X n) :
    principalScalarReduction31 (M.morphisms i j S h) (_root_.Polynomial.X ^ N) n
        (x - (_root_.Polynomial.X : _root_.Polynomial k)^N • M.originalPolyHomXPowTail31 S h i j n N x) =
      principalScalarReduction31 (M.morphisms i j S h) (_root_.Polynomial.X ^ N) n x := by
  let C := M.morphisms i j S h
  let r : _root_.Polynomial k := _root_.Polynomial.X ^ N
  let y := M.originalPolyHomXPowTail31 S h i j n N x
  have hz : (principalScalarSub31 C r n).mkQ (r • y) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ((principalScalarSub_mem31 C r n (r • y)).mpr ⟨y, rfl⟩)
  change (principalScalarSub31 C r n).mkQ (x - r • y) = (principalScalarSub31 C r n).mkQ x
  rw [map_sub, hz, sub_zero]

#print axioms originalPolyHomXPowTail_coeff31
#print axioms originalPolyHomXPowRemainder_coeff31
#print axioms originalPolyHomXPowRemainder_reduction31
end HigherReconstruction.Characteristic.K.Axis.Omission
