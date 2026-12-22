import D5ActualOriginalCanonicalVFrameRead
import HROriginalKMSecondOriginalVFrameIntoAtlas
import HROriginalKMPrincipalRingScheme

/-! Canonical native pivot meets its own original V-frame patch
over the entire pivot. The right-inverse read of that patch arrow
uses localization at 1, not an unverified dense extension. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
open W4Universal OriginalRatioAmbient HROriginalKMPrincipalRingScheme
open OriginalRatioAmbient.HROriginalSecondOriginalVFrameCover
open OriginalRatioAmbient.HROriginalSecondOriginalVFrameLanding
open OriginalRatioAmbient.HROriginalSecondOriginalVFrameIntoAtlas
open OriginalRatioAmbient.HROriginalSecondVAtlasGlue
universe u
variable (K : Type u) [Field K] [CharZero K]

def actualCanonicalVFrameChartLift (r : Fin 5) :
    Spec (CommRingCat.of (EAt K r)) ⟶ originalVFramePatch K (actualOriginalVFrameOfPivot r) r :=
  exactSpecMap ((actualCanonicalVSwitchCollapse K r).comp
    (actualOriginalVFramePivotTransition K (actualOriginalVFrameOfPivot r) r).toRingHom)

theorem actualCanonicalVFrameChartLift_reads_pivot (r : Fin 5) :
    actualCanonicalVFrameChartLift K r ≫ originalVFramePatchToPivot K (actualOriginalVFrameOfPivot r) r =
      𝟙 (Spec (CommRingCat.of (EAt K r))) := by
  let f := actualOriginalVFrameOfPivot r
  let e := actualOriginalVFramePivotTransition K f r
  let q := actualCanonicalVSwitchCollapse K r
  let g := openSwitchedPivot K r (actualOriginalVChangingSlots f r)
  have h : (q.comp e.toRingHom).comp (e.symm.toRingHom.comp g) = RingHom.id (EAt K r) := by
    apply RingHom.ext
    intro a
    change q (e (e.symm (g a))) = a
    rw [RingEquiv.apply_symm_apply]
    exact actualCanonicalVSwitchCollapse_read K r a
  change exactSpecMap (q.comp e.toRingHom) ≫ exactSpecMap e.symm.toRingHom ≫ exactSpecMap g = _
  simp only [exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h,
    CommRingCat.ofHom_id, Spec.map_id]

theorem actualCanonicalVFrameChartLift_reads_atlas (r : Fin 5) :
    actualCanonicalVFrameChartLift K r ≫ originalVFramePatchIncl K (actualOriginalVFrameOfPivot r) r ≫
      originalVFrameIntoAtlas K (actualOriginalVFrameOfPivot r) = vOriginalIncl K r := by
  let f := actualOriginalVFrameOfPivot r
  change actualCanonicalVFrameChartLift K r ≫ originalVFramePatchIncl K f r ≫ originalVFrameIntoAtlas K f = _
  rw [originalVFrameIntoAtlas_on_patch, originalVFramePatchLanding, ← Category.assoc,
    actualCanonicalVFrameChartLift_reads_pivot, Category.id_comp]

#print axioms actualCanonicalVFrameChartLift_reads_pivot
#print axioms actualCanonicalVFrameChartLift_reads_atlas
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
end
