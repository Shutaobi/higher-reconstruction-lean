import HROriginalKMOriginalResidualOffXContainment
import HROriginalKMOriginalResidualOffXPushout
import HROriginalKMOriginalResidualOffGlobal

/-! The whole original five-chart resolution is the base over
literal X′, not just its first pivot. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalResidualOffXGlobal
open W4Universal UniversalResidual HROriginalSecondVAtlasGlue
open HROriginalResidualOffExtremeContainment HROriginalResidualOffXContainment
open UniversalResidual.HROriginalResidualOffX UniversalResidual.HROriginalResidualOffXPushout
open UniversalResidual.HROriginalSecondPivotSpec
open HROriginalKMPrincipalRingScheme HROriginalKMNativeSpecPushout HROriginalFirstWireOffOneChart
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem originalResidualOffX_first_isPullback :
    IsPullback (exactSpecMap (originalOffXSection K)) (𝟙 _) (pivotToV K 0)
      (exactPrincipalSpec (oldVX K)) := by
  simpa only [Spec.map_id] using (nativeSpec_of_ring_pushout (originalResidualOffX_isPushout K)).flip

def originalResidualOffXIntoAtlas : Spec (CommRingCat.of (OriginalOffX K)) ⟶ vOriginalGlued K :=
  exactSpecMap (originalOffXSection K) ≫ vOriginalIncl K 0

theorem originalResidualOffXGlobal_isPullback :
    IsPullback (originalResidualOffXIntoAtlas K) (𝟙 _) (vOriginalToOld K)
      (exactPrincipalSpec (oldVX K)) := by
  letI := vOriginalIncl_open K 0
  letI := exactPrincipalSpec_open (oldVX K)
  refine oneChart_fullPrincipalPullback (vOriginalIncl K 0) (vOriginalToOld K)
    (exactPrincipalSpec (oldVX K)) (exactSpecMap (originalOffXSection K)) ?_
    (residualExtreme_preimage_in_named_pivot K (oldVX K) 0 (residualOffX_point_in_first K))
  rw [vOriginalToOld_reads]
  exact originalResidualOffX_first_isPullback K

#print axioms originalResidualOffX_first_isPullback
#print axioms originalResidualOffXGlobal_isPullback
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalResidualOffXGlobal
