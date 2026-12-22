import D5ActualKMSpinPlusWallUAxisReadsOriginal
import D5ActualKMSpinPlusWallOriginalUSixthOpen

/-! Exact hom on the native localized U wall plane, with literal
target the already constructed original source U line open. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u
variable (K : Type u) [Field K]

def actualKMSpinPlusWallUAxisToLineOpen :
    ActualKMSpinPlusWallUPlane K →+* ActualKMSpinPlusWallUSixthOpen K :=
  (algebraMap (Polynomial (ActualKMSpinPlusWallBase K)) (ActualKMSpinPlusWallUSixthOpen K)).comp
    (actualKMSpinPlusWallUPlaneAxis K)

private theorem actualKMSpinPlusWallUAxisToLineOpen_unit :
    IsUnit (actualKMSpinPlusWallUAxisToLineOpen K (actualKMSpinPlusWallUAmbientD K)) := by
  change IsUnit (algebraMap (Polynomial (ActualKMSpinPlusWallBase K)) (ActualKMSpinPlusWallUSixthOpen K)
    (actualKMSpinPlusWallUPlaneAxis K (actualKMSpinPlusWallUAmbientD K)))
  rw [actualKMSpinPlusWallUAmbientD_reads_original]
  exact IsLocalization.Away.algebraMap_isUnit (S := ActualKMSpinPlusWallUSixthOpen K)
    (actualKMSpinPlusWallUSixthDenom K)

def actualKMSpinPlusWallULocalizedAxis :
    ActualKMSpinPlusWallUAmbientOpen K →+* ActualKMSpinPlusWallUSixthOpen K :=
  IsLocalization.Away.lift (S := ActualKMSpinPlusWallUAmbientOpen K)
    (g := actualKMSpinPlusWallUAxisToLineOpen K) (actualKMSpinPlusWallUAmbientD K)
    (actualKMSpinPlusWallUAxisToLineOpen_unit K)

theorem actualKMSpinPlusWallULocalizedAxis_base (a : ActualKMSpinPlusWallUPlane K) :
    actualKMSpinPlusWallULocalizedAxis K
      (algebraMap (ActualKMSpinPlusWallUPlane K) (ActualKMSpinPlusWallUAmbientOpen K) a) =
      algebraMap (Polynomial (ActualKMSpinPlusWallBase K)) (ActualKMSpinPlusWallUSixthOpen K)
        (actualKMSpinPlusWallUPlaneAxis K a) :=
  IsLocalization.Away.lift_eq (S := ActualKMSpinPlusWallUAmbientOpen K)
    (g := actualKMSpinPlusWallUAxisToLineOpen K) (actualKMSpinPlusWallUAmbientD K)
    (actualKMSpinPlusWallUAxisToLineOpen_unit K) a

#print axioms actualKMSpinPlusWallUAxisToLineOpen_unit
#print axioms actualKMSpinPlusWallULocalizedAxis_base
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
