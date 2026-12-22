import HigherReconstruction.D5ActualOriginalOldSameUEndInjectiveDegreeOneExactPrefixV5
import D5ActualSchemeStalkPointProductEvalCocone
import D5ActualSchemeModuleStalkAddMap
import Mathlib.Algebra.Category.Grp.FilteredColimits

/-! Precomposition of the actual neighborhood cocone on the genuine
End sheaf of the original selected U. With the same categorical first
cokernel this reads the actual zero augmentation composite. No
stalk-module structure or positivity of the source cohomology is used. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas
universe u
variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)

private abbrev sameUEndOnOriginal : (literalSixChartScheme K).Modules :=
  nativeActualMeetEndModuleSheaf
    (NativeD5NamedOldGraphInput.nativeChosenBundle (nativeD5IndependentOldActualGraphInput K) U)

theorem nativeD5OriginalOldSameUEnd_pointProductEvalAddMap_precomp
    {M : (literalSixChartScheme K).Modules}
    {I : NativeActualSchemeStalkModuleFamily (literalSixChartScheme K)}
    (a : sameUEndOnOriginal K U ⟶ M) (f : M ⟶ nativeActualSchemeStalkPointProductSheaf I)
    (x : literalSixChartScheme K) :
    nativeActualSchemeStalkPointProductEvalAddMap (a ≫ f) x =
      nativeActualSchemeModuleStalkAddMap a x ≫ nativeActualSchemeStalkPointProductEvalAddMap f x := by
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro m
  let E := sameUEndOnOriginal K U
  obtain ⟨V, hx, z, hz⟩ := TopCat.Presheaf.germ_exist E.val.presheaf x m
  change nativeActualSchemeStalkPointProductEvalAddMap (a ≫ f) x m =
    nativeActualSchemeStalkPointProductEvalAddMap f x (nativeActualSchemeModuleStalkAddMap a x m)
  rw [← hz]
  calc
    _ = nativeActualSchemeStalkPointProductEval (a ≫ f) hx z :=
      nativeActualSchemeStalkPointProductEvalAddMap_germ (a ≫ f) hx z
    _ = nativeActualSchemeStalkPointProductEval f hx (a.val.app (op V) z) := rfl
    _ = nativeActualSchemeStalkPointProductEvalAddMap f x
        (TopCat.Presheaf.germ M.val.presheaf V x hx (a.val.app (op V) z)) :=
      (nativeActualSchemeStalkPointProductEvalAddMap_germ f hx (a.val.app (op V) z)).symm
    _ = _ := congrArg (fun y : nativeActualSchemeModuleUnderlyingStalk M x =>
      nativeActualSchemeStalkPointProductEvalAddMap f x y)
      (nativeActualSchemeModuleStalkAddMap_germ a hx z).symm

theorem nativeD5OriginalOldSameUEnd_pointProductFirstCokernel_augmentationRead
    (P : NativeActualModuleInjectiveCokernelColumn (sameUEndOnOriginal K U))
    {I : NativeActualSchemeStalkModuleFamily (literalSixChartScheme K)}
    (j : cokernel P.1.f ⟶ nativeActualSchemeStalkPointProductSheaf I)
    (x : literalSixChartScheme K) :
    nativeActualSchemeModuleStalkAddMap P.1.f x ≫
        nativeActualSchemeStalkPointProductEvalAddMap (cokernel.π P.1.f ≫ j) x =
      nativeActualSchemeStalkPointProductEvalAddMap
        (0 : sameUEndOnOriginal K U ⟶ nativeActualSchemeStalkPointProductSheaf I) x := by
  rw [← nativeD5OriginalOldSameUEnd_pointProductEvalAddMap_precomp K U P.1.f (cokernel.π P.1.f ≫ j) x,
    ← Category.assoc, cokernel.condition, zero_comp]

#print axioms nativeD5OriginalOldSameUEnd_pointProductEvalAddMap_precomp
#print axioms nativeD5OriginalOldSameUEnd_pointProductFirstCokernel_augmentationRead
end HigherReconstruction.D5ActualAffine
end
