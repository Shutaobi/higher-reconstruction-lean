import D5ActualModuleEvaluationFreeSectionArrow
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts

/-! On any actual open, the two projections jointly determine a
section of the genuine categorical product of sheaf modules. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
universe u

variable {X : Scheme.{u}}

theorem nativeActualModuleProduct_sections_eq_of_projections (M N : X.Modules) (V : X.Opensᵒᵖ)
    (x y : chartSections V.unop (M ⨯ N))
    (h₁ : (Limits.prod.fst : M ⨯ N ⟶ M).val.app V x =
      (Limits.prod.fst : M ⨯ N ⟶ M).val.app V y)
    (h₂ : (Limits.prod.snd : M ⨯ N ⟶ N).val.app V x =
      (Limits.prod.snd : M ⨯ N ⟶ N).val.app V y) : x = y := by
  let E := SheafOfModules.evaluation.{u} X.ringCatSheaf V
  let R := X.ringCatSheaf.val.obj V
  let a : ModuleCat.of R R ⟶ E.obj (M ⨯ N) := nativeActualModuleEvaluationFreeSectionArrow (M ⨯ N) V x
  let b : ModuleCat.of R R ⟶ E.obj (M ⨯ N) := nativeActualModuleEvaluationFreeSectionArrow (M ⨯ N) V y
  let fst : M ⨯ N ⟶ M := Limits.prod.fst
  let snd : M ⨯ N ⟶ N := Limits.prod.snd
  have ha : a ≫ E.map fst = b ≫ E.map fst := by
    apply ConcreteCategory.hom_ext
    intro r
    change fst.val.app V (r • x) = fst.val.app V (r • y)
    rw [map_smul, map_smul, h₁]
  have hb : a ≫ E.map snd = b ≫ E.map snd := by
    apply ConcreteCategory.hom_ext
    intro r
    change snd.val.app V (r • x) = snd.val.app V (r • y)
    rw [map_smul, map_smul, h₂]
  let L := isLimitOfHasBinaryProductOfPreservesLimit E M N
  have e : a = b := by
    apply L.hom_ext
    rintro ⟨j⟩
    cases j
    · exact ha
    · exact hb
  exact (one_smul R x).symm.trans
    ((congrArg (fun j : ModuleCat.of R R ⟶ E.obj (M ⨯ N) => j (1 : R)) e).trans (one_smul R y))

#print axioms nativeActualModuleProduct_sections_eq_of_projections
end HigherReconstruction.D5ActualAffine
end
