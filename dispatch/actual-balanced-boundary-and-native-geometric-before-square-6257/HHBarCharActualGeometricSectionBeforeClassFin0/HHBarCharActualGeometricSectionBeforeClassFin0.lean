import HigherReconstruction.HHBarCharActualGeometricSectionUnitClassFin0
import HigherReconstruction.HHBarCharActualNativeBalancedSolutionBoundary
import HigherReconstruction.HHBarCharActualNativeBeforeClassHomotopy

/-! Compare precomposition by the original bar augment with precomposition
by the geometric augment after the actual chosen section, on their
native mapping classes and on every true further post-arrow. -/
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

abbrev actualGeometricSectionOrdinaryTarget :=
  (envelopeInclusion (incl ad) (incl_inj ad)).res (diagonalModule hb)

theorem actualGeometricSection_before_cls_fin0
    {Y : ModuleR (enveloped (incl ad) (incl_inj ad)).source}
    (m : ℤ) (z : cycles (maps (actualGeometricSectionOrdinaryTarget ad hb) Y) m) :
    cls (maps (actualAlgebraicGeometricBar ad) Y) m
      (onCycles (before (restrictedAug ad hb) Y) m z) =
    cls (maps (actualAlgebraicGeometricBar ad) Y) m
      (onCycles (before ((actualAlgebraicGeometricAug ad hb).comp
        (actualAlgebraicGeometricSectionSolution_fin0 ad hb).lift) Y) m z) :=
  let σ := actualAlgebraicGeometricSectionSolution_fin0 ad hb
  before_cls_eq_of_native_homotopy (restrictedAug ad hb)
    ((actualAlgebraicGeometricAug ad hb).comp σ.lift)
    (σ.nativeBalancedHomotopy) (σ.nativeBalancedHomotopy_boundary) m z

theorem actualGeometricSection_before_comp_cls_fin0
    {Y Z : ModuleR (enveloped (incl ad) (incl_inj ad)).source}
    (η : Natural (actualGeometricSectionOrdinaryTarget ad hb) Y)
    (m : ℤ) (z : cycles (maps Y Z) m) :
    cls (maps (actualAlgebraicGeometricBar ad) Z) m
      (onCycles (before (η.comp (restrictedAug ad hb)) Z) m z) =
    cls (maps (actualAlgebraicGeometricBar ad) Z) m
      (onCycles (before (η.comp ((actualAlgebraicGeometricAug ad hb).comp
        (actualAlgebraicGeometricSectionSolution_fin0 ad hb).lift)) Z) m z) :=
  actualGeometricSection_before_cls_fin0 ad hb m (onCycles (before η Z) m z)

#print axioms actualGeometricSection_before_cls_fin0
#print axioms actualGeometricSection_before_comp_cls_fin0
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
