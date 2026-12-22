import HigherReconstruction.HHBarCharActualGeometricSectionStrictFixedUnitClassFin0
import HigherReconstruction.HHBarCharActualGeometricRestrictedStrictSendB

/-! The same supplied strict operator and exact closed geometric unit,
read through the same original augmentation on cohomology. -/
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

theorem actualAlgebraicGeometricSectionStrict_projClass_fin0 (m : ℤ)
    (x : cycles (endComplex (embedPotential F)) m) (y : cycles ((probeH hb).c ()) 0)
    (hy : sendB hb 0 y = bUnit hb) :
    onH ((actualAlgebraicGeometricAug ad hb).atObj ()) m
      (actualAlgebraicGeometricSectionStrictEval_fin0 ad hb m x) =
    cls (((envelopeInclusion (incl ad) (incl_inj ad)).res (diagonalModule hb)).c ()) m
      (actualAlgebraicGeometricRestrictedOriginalValue ad hb m x y) := by
  let J := actualAlgebraicGeometricRestrictedProbe ad hb
  let y₀ := actualAlgebraicGeometricRestrictedOriginalUnit ad hb y
  have hu := actualAlgebraicGeometricRestrictedOriginalUnit_reads ad hb y hy
  rw [actualAlgebraicGeometricSectionStrict_unitClass_fin0 ad hb m x y₀ hu]
  change onH ((actualAlgebraicGeometricAug ad hb).atObj ()) m
      (onH (DiagonalAction.test J (M := J) (X := ()) y₀) m
        (cls (maps J J) m (actualAlgebraicGeometricRestrictedStrictCycle ad hb m x))) = _
  rw [onH_cls,onH_cls]
  exact congrArg
    (cls (((envelopeInclusion (incl ad) (incl_inj ad)).res (diagonalModule hb)).c ()) m)
    (actualAlgebraicGeometricRestrictedStrict_projValue ad hb m x y)

#print axioms actualAlgebraicGeometricSectionStrict_projClass_fin0
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
