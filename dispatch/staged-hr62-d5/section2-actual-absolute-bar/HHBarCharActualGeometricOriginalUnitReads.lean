import HigherReconstruction.HHBarCharActualGeometricConeContext
import HigherReconstruction.HHBarCharBiAlgebraicCycles
import HigherReconstruction.DiagonalActionUnit

/-! Exact unit reads for the original geometric and algebraic sources.
The actual closed lift is the old ΦΔ lift, and its image is the
same unit as the marked bar cycle. No replacement resolution enters. -/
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

universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
  {b : I → P k I} {T : Finset I} (ad : Adapted T b)
  {F : P k I} (hb : Splits F b)

theorem actualAlgebraicGeometricAug_lifts_original_testUnit :
    ∃ u : cycles
      (((envelopeInclusion (incl ad) (incl_inj ad)).res
        ((dgAlpha hb).res (DiagonalComparison.evaluated (embed_split hb)))).c ()) 0,
      ((actualAlgebraicGeometricAug ad hb).atObj ()).app 0 u.val =
        ((restrictedAug ad hb).atObj ()).app 0 (testUnit ad).val := by
  obtain ⟨u, hu⟩ := DiagonalOrdinary.lift_unit hb
  refine ⟨u, ?_⟩
  rw [testUnit_apply]
  exact congrArg Subtype.val hu

theorem actualAlgebraicBarFixedUnit_point_cls (p : ℤ) (z : (source ad).bar.cycles p) :
    cls (ordinaryK b) (p+1)
      (restrictedBarValue hb (envelopeInclusion (incl ad) (incl_inj ad))
        (algebraicCycleMap ad hb p z) (testUnit ad)) =
    pointIso ad p ((source ad).bar.chi p ((source ad).bar.cls p z)) := by
  rw [algebraicCycleMap_old, pointIso_cls]
  apply congrArg (cls (ordinaryK b) (p+1))
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (decode k T) (DiagonalBar.coeval_on_unit z (frame ad).unit)

#print axioms actualAlgebraicGeometricAug_lifts_original_testUnit
#print axioms actualAlgebraicBarFixedUnit_point_cls
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
