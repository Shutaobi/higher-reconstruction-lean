import HigherReconstruction.HHBarCharActualGeometricRhoEnvelopePostReadFin0
import HigherReconstruction.HHBarCharActualGeometricRhoEnvelopeStrictReadFin0

/-! Join the two actual restrictions at the same named cohomology class. -/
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

variable (R : Resolution (actualOriginalCompletedProbe_fin0 hb))
  (U : Resolution ((dgAlpha hb).res R.J))

variable (V : Resolution ((envelopeInclusion (incl ad) (incl_inj ad)).res U.J))

private theorem actualGeomRhoEnvelopeAlphaPost_read_fin0 (m : ℤ)
    (x : cycles (endComplex (embedPotential F)) m) :
    actualGeomRhoEnvelopeHMap_fin0 ad hb R U V m (actualGeomRhoAlphaPostH_fin0 hb R U m x) =
    actualGeomRhoEnvelopePostHMap_fin0 ad hb R U V m
      (actualGeomRhoEnvelopeRestrictHMap_fin0 ad hb m (actualGeomRhoAlphaStrictH_fin0 hb m x)) := by
  unfold actualGeomRhoAlphaPostH_fin0
  exact actualGeomRhoEnvelopeHMap_post_fin0 ad hb R U V m (actualGeomRhoAlphaStrictH_fin0 hb m x)

private theorem actualOriginalRhoRestrictedPostClass_explicit_fin0 (m : ℤ)
    (x : cycles (endComplex (embedPotential F)) m) :
    actualGeomRhoEnvelopePostHMap_fin0 ad hb R U V m
      (cls (maps (actualAlgebraicGeometricRestrictedProbe ad hb)
        (actualAlgebraicGeometricRestrictedProbe ad hb)) m
          (actualAlgebraicGeometricRestrictedStrictCycle ad hb m x)) =
      actualOriginalRhoRestrictedPostClass_fin0 ad hb R U V m x := rfl

theorem actualGeomRhoEnvelopeH_read_fin0 (m : ℤ) (x : cycles (endComplex (embedPotential F)) m) :
    actualGeomRhoEnvelopeHMap_fin0 ad hb R U V m (actualGeomRhoAlphaPostH_fin0 hb R U m x) =
      actualOriginalRhoRestrictedPostClass_fin0 ad hb R U V m x := by
  have hRead := actualGeomRhoEnvelopeAlphaPost_read_fin0 ad hb R U V m x
  have hz := actualGeomRhoEnvelopeStrict_cls_fin0 ad hb m x
  have hPost := congrArg (actualGeomRhoEnvelopePostHMap_fin0 ad hb R U V m) hz
  have hRight := actualOriginalRhoRestrictedPostClass_explicit_fin0 ad hb R U V m x
  have hTail := hPost.trans hRight
  exact hRead.trans hTail

theorem actualGeometricOriginalRho_restrict_post_fin0 (m : ℤ)
    (x : cycles (endComplex (embedPotential F)) m) :
    actualOriginalRhoDoubleDerivedClass_fin0 ad hb R U V m x =
      actualOriginalRhoRestrictedPostClass_fin0 ad hb R U V m x := by
  have h := congrArg (actualGeomRhoEnvelopeHMap_fin0 ad hb R U V m)
    (actualGeomRhoAlphaH_read_fin0 hb R U m x)
  exact h.trans (actualGeomRhoEnvelopeH_read_fin0 ad hb R U V m x)

#print axioms actualGeomRhoEnvelopeH_read_fin0
#print axioms actualGeometricOriginalRho_restrict_post_fin0
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
