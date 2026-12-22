import D5ActualOriginalOldSameUPinnedUnitBijective
import D5ActualModuleIsoOfSectionBijective

/-! The direct image used to transport H¹(U) is the one along the
literal original old resolution comparison. Its isomorphism has
the actual canonical unit as forward arrow. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
universe u
variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)

def nativeD5OriginalOldSameUPinnedDirectImageIso :
    U ≅ nativeActualModuleDirectImage (nativeToIndependentOldRawIso K).hom
      ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U) :=
  nativeActualModuleIsoOfSectionBijective
    (nativeD5IndependentOldActualGraph_pinnedChosenUnit K U).toDirectImageHom
    (fun W => nativeD5IndependentOldActualGraph_pinnedChosenUnit_bijective K U W.unop)

theorem nativeD5OriginalOldSameUPinnedDirectImageIso_hom :
    (nativeD5OriginalOldSameUPinnedDirectImageIso K U).hom =
      (nativeD5IndependentOldActualGraph_pinnedChosenUnit K U).toDirectImageHom := rfl

#print axioms nativeD5OriginalOldSameUPinnedDirectImageIso
#print axioms nativeD5OriginalOldSameUPinnedDirectImageIso_hom
end HigherReconstruction.D5ActualAffine
end
