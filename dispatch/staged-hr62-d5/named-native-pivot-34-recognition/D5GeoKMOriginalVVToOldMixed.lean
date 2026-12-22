import D5GeoKMOriginalNativeMixedCompletedVProjection
import D5GeoKMOriginalNativeMixedCompletedPairIso

/-! Both genuine old V pivot maps into a V/V pair then into the same
original mixed ring D(U·Pᵥ). This only refines the pair; it does not
replace either whole pivot by its dense localization. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
open CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry
open W4Universal UniversalResidual W4NativeSpecialization HROriginalFirstUWireSide HROriginalSecondChartOriginalSurface
open HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixArcPairPrincipal
open OriginalRatioAmbient OriginalRatioAmbient.HROriginalSecondPivotBands OriginalRatioAmbient.HROriginalSecondVAtlasPairs
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalCompletedChartPushoutOverWire
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1}) (r s : Fin 5)

variable (K)
def originalVVToOldMixed :
    originalSixPairRing K (some r) (some s) →+* OldVDenseU K :=
  (exactOldVDenseURead K).comp (localizedResidualSigma K r (slotBand r s))

theorem originalVVToOldMixed_first (x : EAt K r) :
    originalVVToOldMixed K r s ((originalSixPairFstRing K (some r) (some s)).hom x) =
      originalMixedPivotOldRead K r x := by
  change exactOldVDenseURead K (localizedResidualSigma K r (slotBand r s) (openSwitchedPivot K r (slotBand r s) x)) = _
  rw [localizedResidualSigma_read]
  exact (originalMixedPivotOldRead_dense r x).symm

theorem originalVVToOldMixed_second (x : EAt K s) :
    originalVVToOldMixed K r s ((originalSixPairSndRing K (some r) (some s)).hom x) =
      originalMixedPivotOldRead K s x := by
  change exactOldVDenseURead K (localizedResidualSigma K r (slotBand r s)
    (vAtlasTRing K r s (openSwitchedPivot K s (slotBand s r) x))) = _
  rw [vAtlasTRing_dense, localizedResidualSigma_read]
  exact (originalMixedPivotOldRead_dense s x).symm

theorem originalVVToOldMixed_over :
    (originalVVToOldMixed K r s).comp (originalSixSurfacePair K (some r) (some s)) =
      originalMixedOldCommonSurfaceArrow (K := K) := by
  calc
    _ = (originalMixedPivotOldRead K r).comp (originalPivotSurfaceScalar K r) :=
      RingHom.ext (fun x => originalVVToOldMixed_first K r s (originalPivotSurfaceScalar K r x))
    _ = _ := originalMixedSomeNone_surface (K := K) r

#print axioms originalVVToOldMixed_first
#print axioms originalVVToOldMixed_second
#print axioms originalVVToOldMixed_over
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
