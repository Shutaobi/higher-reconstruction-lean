import D5ActualNamedOldClosureSameChosenModule
import HROriginalKMPublishedOldClosureVerified

/-! Fix the canonical printed old graph input, rather than an
arbitrary isomorphic model. Its chosen comparison is forced to be
the literal original native-to-independent iso by the actual
schematic-closure mono. Hence the unit of the same transported
bundle is over the original single iso arrow. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
open HROriginalKMOriginalRawClosureMono
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem nativeD5IndependentOldActualGraph_nativeIso_eq :
    (nativeD5IndependentOldActualGraphInput K).nativeIso = nativeToIndependentOldRawIso K := by
  let G := nativeD5IndependentOldActualGraphInput K
  letI : Mono (independentOldRawInAmbient K) :=
    originalRawClosureCandidate_mono K (independentOldRawClosureCandidate K)
  apply Iso.ext
  apply (cancel_mono (independentOldRawInAmbient K)).mp
  exact G.nativeIso_ambient.trans (nativeToIndependentOldRawIso_ambient K).symm

theorem nativeD5IndependentOldActualGraph_independentIso_refl :
    (nativeD5IndependentOldActualGraphInput K).independentIso =
      Iso.refl (independentOldRawScheme K) := by
  apply Iso.ext
  change (nativeToIndependentOldRawIso K).inv ≫ (nativeD5IndependentOldActualGraphInput K).nativeIso.hom =
    𝟙 (independentOldRawScheme K)
  rw [nativeD5IndependentOldActualGraph_nativeIso_eq, Iso.inv_hom_id]

theorem nativeD5IndependentOldActualGraph_chosenComposite :
    (nativeToIndependentOldRawIso K).hom ≫
        (nativeD5IndependentOldActualGraphInput K).independentIso.hom =
      (nativeToIndependentOldRawIso K).hom := by
  rw [nativeD5IndependentOldActualGraph_independentIso_refl]
  exact Category.comp_id _

def nativeD5IndependentOldActualGraph_pinnedChosenUnit (U : (independentOldRawScheme K).Modules) :
    NativeActualRelativeSectionUnit (nativeToIndependentOldRawIso K).hom U
      ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U) :=
  (nativeD5IndependentOldActualGraph_chosenComposite K) ▸
    (nativeD5IndependentOldActualGraphInput K).nativeChosenUnit U

#print axioms nativeD5IndependentOldActualGraph_nativeIso_eq
#print axioms nativeD5IndependentOldActualGraph_independentIso_refl
#print axioms nativeD5IndependentOldActualGraph_pinnedChosenUnit
end HigherReconstruction.D5ActualAffine
end
