import HROriginalKMSixArcPairPrincipal
import HROriginalKMSecondVAtlasPairs

/-! Compare exactly the two original signed residual pivot scalars
on their own common old dense reader. This is a ring readback, not a
choice of smaller opens for the whole original charts. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
open W4Universal UniversalResidual HROriginalSecondChartOriginalSurface
open HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixArcPairPrincipal
open OriginalRatioAmbient OriginalRatioAmbient.HROriginalSecondPivotBands OriginalRatioAmbient.HROriginalSecondVAtlasPairs
universe u
variable (K : Type u) [Field K] [CharZero K] (r s : Fin 5)

theorem originalPivotScalars_dense_eq (x : HROriginalWireBase.Surface K) :
    residualDenseSigma K s (originalPivotSurfaceScalar K s x) =
      residualDenseSigma K r (originalPivotSurfaceScalar K r x) := by
  have h := DFunLike.congr_fun (originalSixSurfacePair_snd K (some r) (some s)) x
  change vAtlasTRing K r s (openSwitchedPivot K s (slotBand s r) (originalPivotSurfaceScalar K s x)) =
    openSwitchedPivot K r (slotBand r s) (originalPivotSurfaceScalar K r x) at h
  calc
    _ = localizedResidualSigma K s (slotBand s r)
          (openSwitchedPivot K s (slotBand s r) (originalPivotSurfaceScalar K s x)) :=
      (localizedResidualSigma_read K s (slotBand s r) _).symm
    _ = localizedResidualSigma K r (slotBand r s)
          (vAtlasTRing K r s (openSwitchedPivot K s (slotBand s r) (originalPivotSurfaceScalar K s x))) :=
      (vAtlasTRing_dense K r s _).symm
    _ = localizedResidualSigma K r (slotBand r s)
          (openSwitchedPivot K r (slotBand r s) (originalPivotSurfaceScalar K r x)) :=
      congrArg (localizedResidualSigma K r (slotBand r s)) h
    _ = _ := localizedResidualSigma_read K r (slotBand r s) _

#print axioms originalPivotScalars_dense_eq
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
