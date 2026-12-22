import D5ActualKMSpinPlusWallMarkedLineToIndependentOldRaw
import D5ActualKMSpinPlusWallOpenGluingSameMap

/-! The genuine reverse identification of the literal two-open source
with the marked relative line is over the same independent old map. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
variable (K : Type u) [Field K]

def actualKMSpinPlusWallSourceMarkedIso :
    ActualKMSpinPlusWallOpenGluing K ≅ markedP1 (ActualKMSpinPlusWallBase K) :=
  (actualKMSpinPlusWallSourceStandardIso K).trans (nativeOrdinaryMarkedProjectiveIso (ActualKMSpinPlusWallBase K))

variable [CharZero K]

theorem actualKMSpinPlusWallSourceMarkedIso_over_old :
    (actualKMSpinPlusWallSourceMarkedIso K).hom ≫ actualKMSpinPlusWallMarkedLineToIndependentOldRaw K =
      actualKMSpinPlusWallOpenGluingToIndependentOldRaw K := by
  calc
    _ = actualKMSpinPlusWallOpenGluingToOriginal K ≫ (nativeToIndependentOldRawIso K).hom := by
      simp only [actualKMSpinPlusWallSourceMarkedIso, Iso.trans_hom,
        actualKMSpinPlusWallMarkedLineToIndependentOldRaw, actualKMSpinPlusWallMarkedLineToOriginal,
        actualKMSpinPlusWallStandardToOriginal, Category.assoc, Iso.hom_inv_id_assoc]
    _ = _ := (actualKMSpinPlusWallOpenGluingToIndependentOldRaw_via_native K).symm

#print axioms actualKMSpinPlusWallSourceMarkedIso
#print axioms actualKMSpinPlusWallSourceMarkedIso_over_old
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
