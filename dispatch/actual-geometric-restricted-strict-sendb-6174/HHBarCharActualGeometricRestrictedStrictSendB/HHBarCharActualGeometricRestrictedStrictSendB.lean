import HigherReconstruction.HHBarCharActualGeometricRestrictedStrictCycle
import HigherReconstruction.DiagonalActionUnit

/-! Test the identical supplied geometric operator on the actual closed ΦΔ
unit and read its projection as the original sendB(hit) cycle. The two
coefficient restrictions change module structures but not these values. -/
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

abbrev actualAlgebraicGeometricRestrictedOriginalUnit
    (y : cycles ((probeH hb).c ()) 0) :
    cycles ((actualAlgebraicGeometricRestrictedProbe ad hb).c ()) 0 :=
  ⟨y.val, y.property⟩

abbrev actualAlgebraicGeometricRestrictedOriginalValue (m : ℤ)
    (x : cycles (endComplex (embedPotential F)) m) (y : cycles ((probeH hb).c ()) 0) :
    cycles (((envelopeInclusion (incl ad) (incl_inj ad)).res (diagonalModule hb)).c ()) m :=
  ⟨(sendB hb m (hit hb x y)).val, (sendB hb m (hit hb x y)).property⟩

theorem actualAlgebraicGeometricRestrictedOriginalUnit_reads
    (y : cycles ((probeH hb).c ()) 0) (hy : sendB hb 0 y = bUnit hb) :
    ((actualAlgebraicGeometricAug ad hb).atObj ()).app 0
      (actualAlgebraicGeometricRestrictedOriginalUnit ad hb y).val =
    ((restrictedAug ad hb).atObj ()).app 0 (testUnit ad).val := by
  rw [testUnit_apply]
  exact congrArg Subtype.val hy

theorem actualAlgebraicGeometricRestrictedStrict_projValue (m : ℤ)
    (x : cycles (endComplex (embedPotential F)) m) (y : cycles ((probeH hb).c ()) 0) :
    onCycles ((actualAlgebraicGeometricAug ad hb).atObj ()) m
      (onCycles (DiagonalAction.test (actualAlgebraicGeometricRestrictedProbe ad hb)
        (M := actualAlgebraicGeometricRestrictedProbe ad hb) (X := ())
          (actualAlgebraicGeometricRestrictedOriginalUnit ad hb y)) m
        (actualAlgebraicGeometricRestrictedStrictCycle ad hb m x)) =
      actualAlgebraicGeometricRestrictedOriginalValue ad hb m x y := by
  apply Subtype.ext
  exact congrArg
    (fun a : ((probeH hb).c ()).X m => ((DiagonalOrdinary.augment hb).atObj ()).app m a)
    (actualAlgebraicGeometricRestrictedStrictCycle_read ad hb m 0 m x (add_zero m)
      (actualAlgebraicGeometricRestrictedOriginalUnit ad hb y).val)

#print axioms actualAlgebraicGeometricRestrictedOriginalUnit_reads
#print axioms actualAlgebraicGeometricRestrictedStrict_projValue
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
