import D5ActualModuleEvaluationFreeSectionArrow
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts

/-! Evaluation on the same open preserves the product of two actual
scheme modules. Its two projections realize any pair of sections
of those modules, without a claim about any epimorphism. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
universe u

variable {X : Scheme.{u}}

theorem nativeActualModuleProduct_sectionPreimage (M N : X.Modules) (V : X.Opensᵒᵖ)
    (x : chartSections V.unop M) (y : chartSections V.unop N) :
    ∃ z : chartSections V.unop (M ⨯ N),
      (Limits.prod.fst : M ⨯ N ⟶ M).val.app V z = x ∧
      (Limits.prod.snd : M ⨯ N ⟶ N).val.app V z = y := by
  let E := SheafOfModules.evaluation.{u} X.ringCatSheaf V
  let R := X.ringCatSheaf.val.obj V
  let a : ModuleCat.of R R ⟶ E.obj M := nativeActualModuleEvaluationFreeSectionArrow M V x
  let b : ModuleCat.of R R ⟶ E.obj N := nativeActualModuleEvaluationFreeSectionArrow N V y
  let L := isLimitOfHasBinaryProductOfPreservesLimit E M N
  let A := BinaryFan.mk a b
  let q : ModuleCat.of R R ⟶ E.obj (M ⨯ N) := L.lift A
  have hx : q ≫ E.map (Limits.prod.fst : M ⨯ N ⟶ M) = a := L.fac A ⟨WalkingPair.left⟩
  have hy : q ≫ E.map (Limits.prod.snd : M ⨯ N ⟶ N) = b := L.fac A ⟨WalkingPair.right⟩
  exact ⟨q (1 : R),
    (congrArg (fun j : ModuleCat.of R R ⟶ E.obj M => j (1 : R)) hx).trans (one_smul R x),
    (congrArg (fun j : ModuleCat.of R R ⟶ E.obj N => j (1 : R)) hy).trans (one_smul R y)⟩

#print axioms nativeActualModuleProduct_sectionPreimage
end HigherReconstruction.D5ActualAffine
end
