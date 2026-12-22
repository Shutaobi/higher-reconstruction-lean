import D5ActualBundleTransportRecoverMap

/-! An actual sheaf-module arrow bijective on every actual open
has its ordinary inverse on those very sections. The inverse's
naturality only uses the given arrow's real restriction square. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u

variable {X : Scheme.{u}} {M N : X.Modules}

def nativeActualModuleIsoOfSectionBijective (f : M ⟶ N)
    (bij : ∀ V : X.Opensᵒᵖ, Function.Bijective
      (fun x : chartSections V.unop M => f.val.app V x)) : M ≅ N := by
  let e (V : X.Opensᵒᵖ) : chartSections V.unop M ≃ₗ[X.ringCatSheaf.val.obj V] chartSections V.unop N :=
    LinearEquiv.ofBijective (f.val.app V).hom (bij V)
  let g : N ⟶ M := by
    refine ⟨{ app := fun V => ModuleCat.ofHom (e V).symm.toLinearMap, naturality := ?_ }⟩
    intro U V a
    ext z
    change (e V).symm (N.val.presheaf.map a z) =
      M.val.presheaf.map a ((e U).symm z)
    apply (e V).injective
    calc
      _ = N.val.presheaf.map a z := (e V).apply_symm_apply (N.val.presheaf.map a z)
      _ = N.val.presheaf.map a (e U ((e U).symm z)) :=
        congrArg (fun y : chartSections U.unop N => N.val.presheaf.map a y) ((e U).apply_symm_apply z).symm
      _ = _ := (PresheafOfModules.naturality_apply f.val a ((e U).symm z)).symm
  refine ⟨f, g, ?_, ?_⟩
  · apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro V
    apply ConcreteCategory.hom_ext
    intro x
    exact (e V).symm_apply_apply x
  · apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro V
    apply ConcreteCategory.hom_ext
    intro x
    exact (e V).apply_symm_apply x

theorem nativeActualModuleIsoOfSectionBijective_hom (f : M ⟶ N)
    (bij : ∀ V : X.Opensᵒᵖ, Function.Bijective
      (fun x : chartSections V.unop M => f.val.app V x)) :
    (nativeActualModuleIsoOfSectionBijective f bij).hom = f :=
  rfl

#print axioms nativeActualModuleIsoOfSectionBijective
#print axioms nativeActualModuleIsoOfSectionBijective_hom
end HigherReconstruction.D5ActualAffine
end
