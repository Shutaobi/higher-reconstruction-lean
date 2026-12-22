import HROriginalKMSecondOriginalVFrameLandingScheme
import HROriginalKMSecondVAtlasGlue

/-!
The actual local arrows from one arbitrary original v-frame into the
genuine named-pivot v scheme, on its true five-open cover. Their old-v
arrow is literally its original coefficient projection. The separate
arbitrary-frame triple comparison supplies their compatibility.
-/

open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalSecondOriginalVFrameLanding

open W4Universal UniversalResidual HROriginalSecondPivotSpec
open HROriginalSecondOriginalVFrameCover HROriginalSecondVAtlasGlue
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (frame : Fin 4 → Bool)

def originalVFramePatchLanding (i : Fin 5) :
    originalVFramePatch K frame i ⟶ vOriginalGlued K :=
  originalVFramePatchToPivot K frame i ≫ vOriginalIncl K i

theorem originalVFramePatchLanding_open (i : Fin 5) :
    IsOpenImmersion (originalVFramePatchLanding K frame i) := by
  letI := originalVFramePatchToPivot_open K frame i
  letI := vOriginalIncl_open K i
  unfold originalVFramePatchLanding
  infer_instance

theorem originalVFramePatchLanding_reads_old (i : Fin 5) :
    originalVFramePatchLanding K frame i ≫ vOriginalToOld K =
      originalVFramePatchIncl K frame i ≫ originalVFrameToOld K frame := by
  rw [originalVFramePatchLanding, Category.assoc, vOriginalToOld_reads, originalVFramePatchToPivot_overOld]

#print axioms originalVFramePatchToPivot_overOld
#print axioms originalVFramePatchLanding_open
#print axioms originalVFramePatchLanding_reads_old

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalSecondOriginalVFrameLanding
