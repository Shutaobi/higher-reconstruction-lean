import HigherReconstruction.HR67NativeMarkedP1OOneGlued
import D5ActualModuleEvaluationFreeSectionArrow
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks

/-! Over every actual open of the same marked P¹, a pair compatible
with the original positive transition is the projection of a unique
section of the global glued O-module. Evaluation preserves this
specific native sheaf pullback. These are also the section lifts
needed for the next local-frame and germ comparisons. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
variable (R : Type u) [CommRing R]

theorem nativeSameFMarkedP1OOneGlued_sections_existsUnique (W : (markedP1 R).Opens)
    (x : chartSections W (nativeSameFMarkedP1OOneChartPush R false))
    (y : chartSections W (nativeSameFMarkedP1OOneChartPush R true))
    (same : (nativeSameFMarkedP1OOneLeftOverlap R).val.app (op W) x =
      (nativeSameFMarkedP1OOneRightOverlap R).val.app (op W) y) :
    ∃! z : chartSections W (nativeSameFMarkedP1OOneGlued R),
      (nativeSameFMarkedP1OOneLeftFrame R).val.app (op W) z = x ∧
        (nativeSameFMarkedP1OOneRightFrame R).val.app (op W) z = y := by
  let V := op W
  let E := SheafOfModules.evaluation.{u} (markedP1 R).ringCatSheaf V
  let S := (markedP1 R).ringCatSheaf.val.obj V
  let M := nativeSameFMarkedP1OOneChartPush R false
  let N := nativeSameFMarkedP1OOneChartPush R true
  let T := nativeSameFMarkedP1OOneGlued R
  let f := nativeSameFMarkedP1OOneLeftOverlap R
  let g := nativeSameFMarkedP1OOneRightOverlap R
  let a : ModuleCat.of S S ⟶ E.obj M := nativeActualModuleEvaluationFreeSectionArrow M V x
  let b : ModuleCat.of S S ⟶ E.obj N := nativeActualModuleEvaluationFreeSectionArrow N V y
  have ab : a ≫ E.map f = b ≫ E.map g := by
    apply ConcreteCategory.hom_ext
    intro r
    change f.val.app V (r • x) = g.val.app V (r • y)
    rw [map_smul, map_smul, same]
  let L := isLimitOfHasPullbackOfPreservesLimit E f g
  let A := PullbackCone.mk a b ab
  let l : ModuleCat.of S S ⟶ E.obj T := L.lift A
  have hl : l ≫ E.map (pullback.fst f g) = a := L.fac A WalkingCospan.left
  have hr : l ≫ E.map (pullback.snd f g) = b := L.fac A WalkingCospan.right
  refine ⟨l (1 : S), ⟨?_, ?_⟩, ?_⟩
  · exact (congrArg (fun j : ModuleCat.of S S ⟶ E.obj M => j (1 : S)) hl).trans (one_smul S x)
  · exact (congrArg (fun j : ModuleCat.of S S ⟶ E.obj N => j (1 : S)) hr).trans (one_smul S y)
  · intro z hz
    let c : ModuleCat.of S S ⟶ E.obj T := nativeActualModuleEvaluationFreeSectionArrow T V z
    have ca : c ≫ E.map (pullback.fst f g) = a := by
      apply ConcreteCategory.hom_ext
      intro r
      change (nativeSameFMarkedP1OOneLeftFrame R).val.app V (r • z) = r • x
      rw [map_smul, hz.1]
    have cb : c ≫ E.map (pullback.snd f g) = b := by
      apply ConcreteCategory.hom_ext
      intro r
      change (nativeSameFMarkedP1OOneRightFrame R).val.app V (r • z) = r • y
      rw [map_smul, hz.2]
    have cl : c = l := PullbackCone.IsLimit.hom_ext L (ca.trans hl.symm) (cb.trans hr.symm)
    exact (one_smul S z).symm.trans (congrArg (fun j : ModuleCat.of S S ⟶ E.obj T => j (1 : S)) cl)

#print axioms nativeSameFMarkedP1OOneGlued_sections_existsUnique
end HigherReconstruction.D5ActualAffine
end
