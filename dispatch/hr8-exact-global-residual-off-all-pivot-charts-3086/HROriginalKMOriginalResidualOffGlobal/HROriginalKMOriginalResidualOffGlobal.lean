import HROriginalKMOriginalResidualOffContainment
import HROriginalKMOriginalResidualOffPushout
import HROriginalKMOriginalFirstWireOffOneChart
import HROriginalKMNativeSpecPushout

/-! Over every one of the actual off-pivot principal opens the
entire v-side residual resolution is the base open, not only
the chosen affine chart. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalResidualOffGlobal

open W4Universal UniversalResidual HROriginalSecondVAtlasGlue
open HROriginalResidualOffContainment UniversalResidual.HROriginalResidualOffSection
open UniversalResidual.HROriginalResidualOffPushout UniversalResidual.HROriginalSecondPivotSpec
open HROriginalKMPrincipalRingScheme HROriginalKMNativeSpecPushout HROriginalFirstWireOffOneChart
universe u
variable (K : Type u) [Field K]
variable (r : Fin 5)

theorem originalResidualOffPivot_isPullback :
    IsPullback (exactSpecMap (offPivotSection K r)) (𝟙 _) (pivotToV K r)
      (exactPrincipalSpec (offPivotOtherDen K r)) := by
  simpa only [Spec.map_id] using (nativeSpec_of_ring_pushout (originalResidualOffPivot_isPushout K r)).flip

variable [CharZero K]

def originalResidualOffIntoVAtlas : Spec (CommRingCat.of (OffPivotOtherOpen K r)) ⟶ vOriginalGlued K :=
  exactSpecMap (offPivotSection K r) ≫ vOriginalIncl K r

theorem originalResidualOffGlobal_isPullback :
    IsPullback (originalResidualOffIntoVAtlas K r) (𝟙 _) (vOriginalToOld K)
      (exactPrincipalSpec (offPivotOtherDen K r)) := by
  letI := vOriginalIncl_open K r
  letI := exactPrincipalSpec_open (offPivotOtherDen K r)
  refine oneChart_fullPrincipalPullback (vOriginalIncl K r) (vOriginalToOld K)
    (exactPrincipalSpec (offPivotOtherDen K r)) (exactSpecMap (offPivotSection K r)) ?_
    (residualOff_preimage_in_named_pivot K r)
  rw [vOriginalToOld_reads]
  exact originalResidualOffPivot_isPullback K r

#print axioms originalResidualOffPivot_isPullback
#print axioms originalResidualOffGlobal_isPullback

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalResidualOffGlobal
