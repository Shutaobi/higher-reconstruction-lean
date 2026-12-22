import HigherReconstruction.DiagonalKellerResidue
import HigherReconstruction.DiagonalStrictUnit

/-!
# The pullback used before the primitive-recognition argument

Two Keller restrictions at the two generators of one enhancement, followed
by the inverse of the actual comparison for the adapted dg subalgebra.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone DiagonalRegularCoefficients
open BarTriangular BarCoderivation BarDesuspension HHBarMap
open DiagonalBar (Frame)
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
    {b : I → P k I} {T : Finset I} {F : P k I} {p q : ℤ} (ad : Adapted T b)
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 125000
open GeneratorAction
universe c d a
namespace Keller
variable {C : Type c} [CategoryTheory.Category.{d} C] [CategoryTheory.Preadditive C]
    {D : Triangles C} {X Y : C}
variable {A : Ambient k D} (M : Restriction A b X) (hM : Keller46 M)
  {J : Type v} [Fintype J] [DecidableEq J] {f : J → P k J} (N : Restriction A f Y)
  (hN : Keller46 N) (hc : Clean T b)
namespace Restriction

def pull (hM : Keller46 M) (hN : Keller46 N) (p : ℤ) :
    (fullSource f).bar.HH p ≃ₗ[k] (source ad).bar.HH p :=
  ((N.equ hN p).symm.trans (M.equ hM p)).trans ((comparison ad).equiv p).symm

theorem pull_spec (x : (fullSource f).bar.HH p) :
    (comparison ad).equiv p (pull ad M N hM hN p x) =
      M.restrict p ((N.equ hN p).symm x) :=
  LinearEquiv.apply_symm_apply _ _

theorem lift_bracket (x : (fullSource f).bar.HH p) (y : (fullSource f).bar.HH q) :
    (N.equ hN (p+q)).symm ((fullSource f).bar.bracket p q x y) =
      A.bracket p q ((N.equ hN p).symm x) ((N.equ hN q).symm y) := by
  apply (N.equ hN (p+q)).injective
  rw [LinearEquiv.apply_symm_apply]
  change _ = N.restrict (p+q) _
  rw [hN.bracket]
  change _ = (fullSource f).bar.bracket p q ((N.equ hN p) ((N.equ hN p).symm x))
      ((N.equ hN q) ((N.equ hN q).symm y))
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

theorem pull_bracket (x : (fullSource f).bar.HH p) (y : (fullSource f).bar.HH q) :
    pull ad M N hM hN (p+q) ((fullSource f).bar.bracket p q x y) =
      (source ad).bar.bracket p q (pull ad M N hM hN p x) (pull ad M N hM hN q y) := by
  apply ((comparison ad).equiv (p+q)).injective
  rw [bracket_comparison,pull_spec,pull_spec,pull_spec,lift_bracket,hM.bracket]

theorem pull_one : pull ad M N hM hN (-1) (Vector.one f) = strictOne ad := by
  apply ((comparison ad).equiv (-1)).injective
  have e : (N.equ hN (-1)).symm (Vector.one f) = A.unit :=
    (N.equ hN (-1)).symm_apply_eq.mpr hN.unit.symm
  rw [pull_spec,e,hM.unit,comparison_one]

theorem origin_pull (x : (fullSource f).bar.HH (-1)) :
    atOrigin ad hc (-1) ((source ad).bar.chi (-1) (pull ad M N hM hN (-1) x)) =
      M.matrix hc ((A.action ((N.equ hN (-1)).symm x)).value X) := by
  rw [M.eval,M.matrix_eq,← reduce_point,← chi_comparison,pull_spec]
  rfl

theorem origin_nil (i : J) :
    IsNilpotent (atOrigin ad hc (-1)
      ((source ad).bar.chi (-1) (pull ad M N hM hN (-1) (Vector.z f i)))) := by
  rw [origin_pull]
  exact M.matrix_nil hc (N.nil_at hN i X)

#print axioms pull_bracket
#print axioms pull_one
#print axioms origin_pull
#print axioms origin_nil
end Restriction
end Keller
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
