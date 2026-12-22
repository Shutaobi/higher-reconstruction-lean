import HigherReconstruction.HHBarCharActualGeometricRestrictedStrictHReadsFin0
import HigherReconstruction.HHBarCharActualNativeDerivedPostSquare

/-! Instantiate the two genuine coefficient restrictions separately,
with all source and target modules pinned before comparing classes. -/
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

abbrev actualOriginalCompletedProbe_fin0 :=
  DiagonalComparison.evaluated (embed_split hb)

abbrev actualOriginalAbsoluteProbe_fin0 :=
  (dgAlpha hb).res (actualOriginalCompletedProbe_fin0 hb)

theorem actualGeomAbsoluteDerived_post_H_fin0
    (R : Resolution (actualOriginalCompletedProbe_fin0 hb))
    (U : Resolution ((dgAlpha hb).res R.J)) (m : ℤ)
    (z : H (maps (actualOriginalCompletedProbe_fin0 hb) (actualOriginalCompletedProbe_fin0 hb)) m) :
    onH ((dgAlpha hb).derived (actualOriginalCompletedProbe_fin0 hb) U) m
      (reduceH (constantMap k (Fin n)) (maps (actualOriginalCompletedProbe_fin0 hb) R.J) m
        (onH (postLinear (actualOriginalCompletedProbe_fin0 hb) R.unit) m z)) =
    onH (postLinear (actualOriginalAbsoluteProbe_fin0 hb)
        (U.unit.comp ((dgAlpha hb).resNat R.unit))) m
      (onH ((dgAlpha hb).resMaps (actualOriginalCompletedProbe_fin0 hb)
          (actualOriginalCompletedProbe_fin0 hb)) m
        (reduceH (constantMap k (Fin n)) (maps (actualOriginalCompletedProbe_fin0 hb)
          (actualOriginalCompletedProbe_fin0 hb)) m z)) :=
  (dgAlpha hb).actualDerived_post_onH (M := actualOriginalCompletedProbe_fin0 hb)
    (N := actualOriginalCompletedProbe_fin0 hb) (J := R.J) R.unit U m z

theorem actualGeomEnvelopeDerived_post_H_fin0 {Z : ModuleR (absoluteAlgebra b).source}
    (j : Natural (actualOriginalAbsoluteProbe_fin0 hb) Z)
    (V : Resolution ((envelopeInclusion (incl ad) (incl_inj ad)).res Z)) (m : ℤ)
    (z : H (maps (actualOriginalAbsoluteProbe_fin0 hb) (actualOriginalAbsoluteProbe_fin0 hb)) m) :
    onH ((envelopeInclusion (incl ad) (incl_inj ad)).derived
      (actualOriginalAbsoluteProbe_fin0 hb) V) m
      (reduceH (RingHom.id k) (maps (actualOriginalAbsoluteProbe_fin0 hb) Z) m
        (onH (postLinear (actualOriginalAbsoluteProbe_fin0 hb) j) m z)) =
    onH (postLinear (actualAlgebraicGeometricRestrictedProbe ad hb)
        (V.unit.comp ((envelopeInclusion (incl ad) (incl_inj ad)).resNat j))) m
      (onH ((envelopeInclusion (incl ad) (incl_inj ad)).resMaps
          (actualOriginalAbsoluteProbe_fin0 hb) (actualOriginalAbsoluteProbe_fin0 hb)) m
        (reduceH (RingHom.id k) (maps (actualOriginalAbsoluteProbe_fin0 hb)
          (actualOriginalAbsoluteProbe_fin0 hb)) m z)) :=
  (envelopeInclusion (incl ad) (incl_inj ad)).actualDerived_post_onH
    (M := actualOriginalAbsoluteProbe_fin0 hb) (N := actualOriginalAbsoluteProbe_fin0 hb)
    (J := Z) j V m z

#print axioms actualGeomAbsoluteDerived_post_H_fin0
#print axioms actualGeomEnvelopeDerived_post_H_fin0
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
