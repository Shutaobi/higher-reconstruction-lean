import HigherReconstruction.HHBarCharActualGeometricPostLinearQuasiFin0
import HigherReconstruction.HHBarCharActualGeometricOriginalFixedUnitEvalFin0
import HigherReconstruction.HHBarCharBiAlgebraicClass

/-! The native lift class is determined before any resolved absolute
diagonal is chosen. Only the actual geometric postcomposition and the
old algebraic class map enter this read. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open DiagonalEnriched DiagonalOrdinary.Biaction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
open DiagonalRegularCoefficients FormalCoordinateErasure FormalSeriesPartial
open BarTriangular BarCoderivation BarDesuspension HHBarMap

variable {k : Type} {n : ℕ} [Field k] [CharZero k]
  {b : Fin n → P k (Fin n)} {T : Finset (Fin n)} (ad : Adapted T b)
  {F : P k (Fin n)} (hb : Splits F b)

private theorem actualOriginalGeometricPostClass_bij_fin0 (m : ℤ) :
    Function.Bijective (onH (actualAlgebraicGeometricPost ad hb) m) :=
  onH_bij (actualAlgebraicGeometricPost ad hb)
    (actualAlgebraicGeometricPostLinear_quasi_fin0 ad hb) m

private def actualOriginalGeometricPostClassEquiv_fin0 (m : ℤ) :
    H (actualAlgebraicGeometricHomComplex ad hb) m ≃ H (algebraicHomComplex ad hb) m :=
  Equiv.ofBijective (onH (actualAlgebraicGeometricPost ad hb) m)
    (actualOriginalGeometricPostClass_bij_fin0 ad hb m)

def actualOriginalGeometricLiftClass_fin0 (p : ℤ) (u : (source ad).bar.HH p) :
    H (actualAlgebraicGeometricHomComplex ad hb) (p+1) :=
  (actualOriginalGeometricPostClassEquiv_fin0 ad hb (p+1)).symm
    (algebraicToBimodule ad hb p u)

theorem actualOriginalGeometricLiftClass_post_fin0 (p : ℤ) (u : (source ad).bar.HH p) :
    onH (actualAlgebraicGeometricPost ad hb) (p+1)
        (actualOriginalGeometricLiftClass_fin0 ad hb p u) =
      algebraicToBimodule ad hb p u :=
  (actualOriginalGeometricPostClassEquiv_fin0 ad hb (p+1)).apply_symm_apply _

theorem actualOriginalGeometricLiftClass_of_lift_fin0 (p : ℤ) (z : (source ad).bar.cycles p)
    (w : cycles (actualAlgebraicGeometricHomComplex ad hb) (p+1))
    (c : (algebraicHomComplex ad hb).X p)
    (hc : (actualAlgebraicGeometricPost ad hb).app (p+1) w.val +
      (algebraicHomComplex ad hb).d p c = (algebraicCycleMap ad hb p z).val) :
    cls (actualAlgebraicGeometricHomComplex ad hb) (p+1) w =
      actualOriginalGeometricLiftClass_fin0 ad hb p ((source ad).bar.cls p z) := by
  apply (actualOriginalGeometricPostClass_bij_fin0 ad hb (p+1)).injective
  have hz : algebraicToBimodule ad hb p ((source ad).bar.cls p z) =
      cls (algebraicHomComplex ad hb) (p+1) (algebraicCycleMap ad hb p z) :=
    (algebraicToBimodule_cls ad hb z).trans
      (congrArg (cls (algebraicHomComplex ad hb) (p+1)) (algebraicCycleMap_old ad hb z).symm)
  calc
    _ = cls (algebraicHomComplex ad hb) (p+1) (algebraicCycleMap ad hb p z) :=
      actualAlgebraicGeometricCycle_post_cls_fin0 ad hb p z w c hc
    _ = algebraicToBimodule ad hb p ((source ad).bar.cls p z) := hz.symm
    _ = _ := (actualOriginalGeometricLiftClass_post_fin0 ad hb p ((source ad).bar.cls p z)).symm

theorem actualOriginalGeometricLiftClass_unique_fin0 (p : ℤ)
    (z₀ z₁ : (source ad).bar.cycles p)
    (w₀ w₁ : cycles (actualAlgebraicGeometricHomComplex ad hb) (p+1))
    (c₀ c₁ : (algebraicHomComplex ad hb).X p)
    (h₀ : (actualAlgebraicGeometricPost ad hb).app (p+1) w₀.val +
      (algebraicHomComplex ad hb).d p c₀ = (algebraicCycleMap ad hb p z₀).val)
    (h₁ : (actualAlgebraicGeometricPost ad hb).app (p+1) w₁.val +
      (algebraicHomComplex ad hb).d p c₁ = (algebraicCycleMap ad hb p z₁).val)
    (hz : (source ad).bar.cls p z₀ = (source ad).bar.cls p z₁) :
    cls (actualAlgebraicGeometricHomComplex ad hb) (p+1) w₀ =
      cls (actualAlgebraicGeometricHomComplex ad hb) (p+1) w₁ := by
  calc
    _ = actualOriginalGeometricLiftClass_fin0 ad hb p ((source ad).bar.cls p z₀) :=
      actualOriginalGeometricLiftClass_of_lift_fin0 ad hb p z₀ w₀ c₀ h₀
    _ = actualOriginalGeometricLiftClass_fin0 ad hb p ((source ad).bar.cls p z₁) :=
      congrArg (actualOriginalGeometricLiftClass_fin0 ad hb p) hz
    _ = _ := (actualOriginalGeometricLiftClass_of_lift_fin0 ad hb p z₁ w₁ c₁ h₁).symm

#print axioms actualOriginalGeometricLiftClass_post_fin0
#print axioms actualOriginalGeometricLiftClass_of_lift_fin0
#print axioms actualOriginalGeometricLiftClass_unique_fin0
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
