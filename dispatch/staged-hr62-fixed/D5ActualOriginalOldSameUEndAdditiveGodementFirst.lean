import D5ActualSchemeModuleAdditiveGodementUnit
import D5ActualSchemePointProductSheafness
import D5ActualNamedOldClosureSameChosenModule
import D5ActualMeetEndModuleSheaf

/-! First actual additive Godement term of the original marked-bundle
End sheaf. Its augmentation is injective on the genuine opens and
all its restrictions are surjective. This does not construct an
injective module resolution or identify any positive cohomology. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas
universe u
variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)

abbrev nativeD5OriginalOldSameUEndGodementSource : (literalSixChartScheme K).Modules :=
  nativeActualMeetEndModuleSheaf
    (NativeD5NamedOldGraphInput.nativeChosenBundle (nativeD5IndependentOldActualGraphInput K) U)

def nativeD5OriginalOldSameUEndGodementFirst :
    TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of (literalSixChartScheme K)) :=
  ⟨nativeActualSchemeModuleAdditiveGodement (nativeD5OriginalOldSameUEndGodementSource K U),
    nativeActualSchemePointProductPresheaf_isSheaf
      (nativeActualSchemeModuleUnderlyingStalk (nativeD5OriginalOldSameUEndGodementSource K U))⟩

theorem nativeD5OriginalOldSameUEndGodementFirst_augmentation_injective
    (V : (literalSixChartScheme K).Opens) :
    Function.Injective
      (fun z : chartSections V (nativeD5OriginalOldSameUEndGodementSource K U) =>
        (nativeActualSchemeModuleAdditiveGodementUnit
          (nativeD5OriginalOldSameUEndGodementSource K U)).app (op V) z) :=
  nativeActualSchemeModuleAdditiveGodementUnit_app_injective
    (nativeD5OriginalOldSameUEndGodementSource K U) V

theorem nativeD5OriginalOldSameUEndGodementFirst_restriction_surjective
    {V W : (literalSixChartScheme K).Opensᵒᵖ} (a : V ⟶ W) :
    Function.Surjective
      (fun z : NativeActualSchemePointProductSections
          (nativeActualSchemeModuleUnderlyingStalk (nativeD5OriginalOldSameUEndGodementSource K U))
          V.unop =>
        (nativeActualSchemeModuleAdditiveGodement
          (nativeD5OriginalOldSameUEndGodementSource K U)).map a z) :=
  nativeActualSchemePointProductPresheaf_map_surjective
    (nativeActualSchemeModuleUnderlyingStalk (nativeD5OriginalOldSameUEndGodementSource K U)) a

#print axioms nativeD5OriginalOldSameUEndGodementFirst
#print axioms nativeD5OriginalOldSameUEndGodementFirst_augmentation_injective
#print axioms nativeD5OriginalOldSameUEndGodementFirst_restriction_surjective
end HigherReconstruction.D5ActualAffine
end
