import HigherReconstruction.HHBarCharActualGeometricConeContext
import HigherReconstruction.DiagonalStrictProduct
import HigherReconstruction.DiagonalDGARestrict
import HigherReconstruction.DiagonalDGAClasses

/-! Restrict the very same closed geometric endomorphism of Δ along both
original coefficient maps, keeping the fixed-object evaluation literal. -/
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

abbrev actualAlgebraicGeometricRestrictedProbe :=
  (envelopeInclusion (incl ad) (incl_inj ad)).res
    ((dgAlpha hb).res (DiagonalComparison.evaluated (embed_split hb)))

def actualAlgebraicGeometricRestrictedStrictCycle (m : ℤ)
    (x : cycles (endComplex (embedPotential F)) m) :
    cycles (maps (actualAlgebraicGeometricRestrictedProbe ad hb)
      (actualAlgebraicGeometricRestrictedProbe ad hb)) m :=
  let L := DiagonalComparison.evaluated (embed_split hb)
  let M := (dgAlpha hb).res L
  let v := onCycles (DiagonalComparison.strict (embed_split hb)) m x
  let w := onCycles ((dgAlpha hb).resMaps L L) m
    (DiagonalDGA.reduceCycle (D := maps L L) (constantMap k I) v)
  onCycles ((envelopeInclusion (incl ad) (incl_inj ad)).resMaps M M) m
    (DiagonalDGA.reduceCycle (D := maps M M) (RingHom.id k) w)

theorem actualAlgebraicGeometricRestrictedStrictCycle_read (m q t : ℤ)
    (x : cycles (endComplex (embedPotential F)) m) (e : m+q=t)
    (y : ((actualAlgebraicGeometricRestrictedProbe ad hb).c ()).X q) :
    (actualAlgebraicGeometricRestrictedStrictCycle ad hb m x).val.val () q t ⟨e⟩ y =
      ((DiagonalComparison.strict (embed_split hb)).app m x.val).val () q t ⟨e⟩ y := rfl

#print axioms actualAlgebraicGeometricRestrictedStrictCycle_read
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
