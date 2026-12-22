import D5ActualOriginalOldWirePolarisationRestrictions
import D5ActualOriginalOldWirePolarisationHomogeneousPair
import D5ActualUnitInclusionFromGlobalSection
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-! Positive gluing on the actual old resolution. The right
preimage coefficient is multiplied by the same old overlap
coordinate t, so the two actual chart restrictions land in
the original common structure module. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas
universe u
variable (K : Type u) [Field K] [CharZero K]

def nativeD5OriginalOldPolarisationOverlapTwist (j : Option (Fin 4)) :
    End (nativeStructureModule (OriginalOldWirePolarisationOverlap K j)) :=
  nativeActualUnitInclusionOfSection (nativeStructureModule (OriginalOldWirePolarisationOverlap K j))
    (show chartSections (⊤ : (OriginalOldWirePolarisationOverlap K j).Opens)
      (nativeStructureModule (OriginalOldWirePolarisationOverlap K j)) from
      (originalOldWirePolarisationTransition K j).val)

def nativeD5OriginalOldPolarisationRightOverlap (j : Option (Fin 4)) :
    nativeD5OriginalOldPolarisationChartPush K j true ⟶ nativeD5OriginalOldPolarisationOverlapPush K j :=
  nativeD5OriginalOldPolarisationChartToOverlap K j true ≫
    nativeSameFActualModuleDirectImageMap (originalOldWirePolarisationOverlapIncl K j)
      (nativeD5OriginalOldPolarisationOverlapTwist K j)

def nativeD5OriginalOldPolarisationPositiveGlue (j : Option (Fin 4)) :
    (independentOldRawScheme K).Modules :=
  pullback (nativeD5OriginalOldPolarisationChartToOverlap K j false)
    (nativeD5OriginalOldPolarisationRightOverlap K j)

theorem nativeD5OriginalOldPolarisationPositiveGlue_pasting (j : Option (Fin 4)) :
    IsPullback
      (pullback.fst (nativeD5OriginalOldPolarisationChartToOverlap K j false)
        (nativeD5OriginalOldPolarisationRightOverlap K j))
      (pullback.snd (nativeD5OriginalOldPolarisationChartToOverlap K j false)
        (nativeD5OriginalOldPolarisationRightOverlap K j))
      (nativeD5OriginalOldPolarisationChartToOverlap K j false)
      (nativeD5OriginalOldPolarisationRightOverlap K j) :=
  IsPullback.of_hasPullback _ _

#print axioms nativeD5OriginalOldPolarisationOverlapTwist
#print axioms nativeD5OriginalOldPolarisationPositiveGlue
#print axioms nativeD5OriginalOldPolarisationPositiveGlue_pasting
end HigherReconstruction.D5ActualAffine
end
