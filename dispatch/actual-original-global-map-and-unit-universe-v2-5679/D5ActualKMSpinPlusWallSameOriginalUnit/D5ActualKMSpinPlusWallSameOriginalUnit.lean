import D5ActualKMSpinPlusWallOpenGluingSameMap
import D5ActualRelativeAffineUnitAlongComposite

/-! Transport the two actual units of the same supplied original
bundle to the direct 32-chart wall map. Never select a new old bundle. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalSecondSixthGlue
open HigherReconstruction.D5ActualAffine
universe u
variable (K : Type u) [Field K] [CharZero K]
variable {U : (independentOldRawScheme K).Modules} {V : (literalSixChartScheme K).Modules}
  {T : (ActualKMSpinPlusWallOpenGluing K).Modules}

def actualKMSpinPlusWallSameOriginalUnit
    (η : NativeActualRelativeSectionUnit (nativeToIndependentOldRawIso K).hom U V)
    (θ : NativeActualRelativeSectionUnit (actualKMSpinPlusWallOpenGluingToOriginal K) V T) :
    NativeActualRelativeSectionUnit (actualKMSpinPlusWallOpenGluingToIndependentOldRaw K) U T :=
  (actualKMSpinPlusWallOpenGluingToIndependentOldRaw_via_native K).symm ▸ η.alongComposite θ

theorem actualKMSpinPlusWallSameOriginalUnit_affine
    (η : NativeActualRelativeSectionUnit (nativeToIndependentOldRawIso K).hom U V)
    (θ : NativeActualRelativeSectionUnit (actualKMSpinPlusWallOpenGluingToOriginal K) V T)
    (W : (independentOldRawScheme K).Opens) (hη : η.IsActualAffineBaseChange W)
    (hθ : θ.IsActualAffineBaseChange ((nativeToIndependentOldRawIso K).hom ⁻¹ᵁ W)) :
    (actualKMSpinPlusWallSameOriginalUnit K η θ).IsActualAffineBaseChange W :=
  NativeActualRelativeSectionUnit.transport_isActualAffineBaseChange
    (actualKMSpinPlusWallOpenGluingToIndependentOldRaw_via_native K).symm
    (η.alongComposite θ) W (η.alongComposite_isActualAffineBaseChange θ W hη hθ)

#print axioms actualKMSpinPlusWallSameOriginalUnit_affine
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
