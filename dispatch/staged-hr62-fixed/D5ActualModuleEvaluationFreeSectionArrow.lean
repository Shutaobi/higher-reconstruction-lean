import D5ActualModuleKernelLiftEpiOfCoverPreimages

/-! Represent one section at an actual scheme-module evaluation as
the map from its free rank-one module. The section is exactly its
value at 1; this uses no arbitrary-open exactness of evaluation. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u

variable {X : Scheme.{u}}

def nativeActualModuleEvaluationFreeSectionArrow
    (M : X.Modules) (V : X.Opensᵒᵖ) (x : chartSections V.unop M) :
    ModuleCat.of (X.ringCatSheaf.val.obj V) (X.ringCatSheaf.val.obj V) ⟶
      (SheafOfModules.evaluation.{u} X.ringCatSheaf V).obj M := by
  let R := X.ringCatSheaf.val.obj V
  let N := (SheafOfModules.evaluation.{u} X.ringCatSheaf V).obj M
  let e : R →ₗ[R] N :=
    { toFun := fun r => r • x
      map_add' := fun r s => add_smul r s x
      map_smul' := fun r s => mul_smul r s x }
  exact ModuleCat.ofHom e

theorem nativeActualModuleEvaluationFreeSectionArrow_apply
    (M : X.Modules) (V : X.Opensᵒᵖ) (x : chartSections V.unop M) (r : X.ringCatSheaf.val.obj V) :
    nativeActualModuleEvaluationFreeSectionArrow M V x r = r • x :=
  rfl

#print axioms nativeActualModuleEvaluationFreeSectionArrow
#print axioms nativeActualModuleEvaluationFreeSectionArrow_apply
end HigherReconstruction.D5ActualAffine
end
