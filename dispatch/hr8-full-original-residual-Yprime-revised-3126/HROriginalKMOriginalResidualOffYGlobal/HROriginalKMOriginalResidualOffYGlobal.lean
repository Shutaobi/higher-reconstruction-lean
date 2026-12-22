import HROriginalKMOriginalResidualOffYContainment
import HROriginalKMOriginalResidualOffYPushout
import HROriginalKMOriginalResidualOffGlobal

/-! The whole original five-chart resolution is the base over the
literal Y′ principal open, not just the final-pivot chart. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalResidualOffYGlobal
open W4Universal UniversalResidual HROriginalSecondVAtlasGlue
open HROriginalResidualOffExtremeContainment HROriginalResidualOffYContainment
open UniversalResidual.HROriginalResidualOffY UniversalResidual.HROriginalResidualOffYPushout
open UniversalResidual.HROriginalSecondPivotSpec
open HROriginalKMPrincipalRingScheme HROriginalKMNativeSpecPushout HROriginalFirstWireOffOneChart
universe u
variable (K : Type u) [Field K]

theorem originalResidualOffY_last_isPullback :
    IsPullback (exactSpecMap (originalOffYSection K)) (𝟙 _) (pivotToV K 4)
      (exactPrincipalSpec (oldVY K)) := by
  simpa only [Spec.map_id] using (nativeSpec_of_ring_pushout (originalResidualOffY_isPushout K)).flip

variable [CharZero K]

def originalResidualOffYIntoAtlas : Spec (CommRingCat.of (OriginalOffY K)) ⟶ vOriginalGlued K :=
  exactSpecMap (originalOffYSection K) ≫ vOriginalIncl K 4

theorem originalResidualOffYGlobal_isPullback :
    IsPullback (originalResidualOffYIntoAtlas K) (𝟙 _) (vOriginalToOld K)
      (exactPrincipalSpec (oldVY K)) := by
  letI := vOriginalIncl_open K 4
  letI := exactPrincipalSpec_open (oldVY K)
  refine oneChart_fullPrincipalPullback (vOriginalIncl K 4) (vOriginalToOld K)
    (exactPrincipalSpec (oldVY K)) (exactSpecMap (originalOffYSection K)) ?_
    (residualExtreme_preimage_in_named_pivot K (oldVY K) 4 (residualOffY_point_in_last K))
  rw [vOriginalToOld_reads]
  exact originalResidualOffY_last_isPullback K

#print axioms originalResidualOffY_last_isPullback
#print axioms originalResidualOffYGlobal_isPullback
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalResidualOffYGlobal
