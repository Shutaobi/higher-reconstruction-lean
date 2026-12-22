import D5ActualSchemePointProductPresheaf
import Mathlib.Topology.Sheaves.Stalks

/-! Give the point product its actual structure-sheaf action:
the x-coordinate uses the genuine ring germ Γ(W,O)→Oₓ.
Restriction is semilinear over the literal Γ(U,O)→Γ(V,O),
not over an independent scalar dictionary. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}}

abbrev NativeActualSchemeStalkModuleFamily (X : Scheme.{u}) :=
  ∀ x : X, ModuleCat.{u} (X.presheaf.stalk x)

abbrev nativeActualSchemeStalkPointGroups (I : NativeActualSchemeStalkModuleFamily X) :
    X → AddCommGrpCat.{u} :=
  fun x => AddCommGrpCat.of (I x)

def nativeActualSchemeStalkPointProductModules (I : NativeActualSchemeStalkModuleFamily X) :
    PresheafOfModules X.ringCatSheaf.val := by
  let F := nativeActualSchemePointProductPresheaf (nativeActualSchemeStalkPointGroups I)
  letI (V : X.Opensᵒᵖ) (x : {x : X // x ∈ V.unop}) :
      Module (X.ringCatSheaf.val.obj V) (I x.val) :=
    Module.compHom (I x.val) (X.presheaf.germ V.unop x.val x.property).hom
  letI (V : X.Opensᵒᵖ) : Module (X.ringCatSheaf.val.obj V) (F.obj V) :=
    show Module (X.ringCatSheaf.val.obj V) (∀ x : {x : X // x ∈ V.unop}, I x.val) from inferInstance
  have hlin ⦃U V : X.Opensᵒᵖ⦄ (f : U ⟶ V) (r : X.ringCatSheaf.val.obj U) (z : F.obj U) :
      F.map f (r • z) = (X.ringCatSheaf.val.map f).hom r • F.map f z := by
    funext x
    let y : {x : X // x ∈ U.unop} := ⟨x.val, leOfHom f.unop x.property⟩
    let z₀ : I x.val := z y
    let a := (X.presheaf.germ U.unop x.val y.property).hom r
    let b := (X.presheaf.germ V.unop x.val x.property).hom ((X.ringCatSheaf.val.map f).hom r)
    have hb : b = a := TopCat.Presheaf.germ_res_apply' X.presheaf f x.val x.property r
    change a • z₀ = b • z₀
    exact congrArg (fun t : X.presheaf.stalk x.val => t • z₀) hb.symm
  exact PresheafOfModules.ofPresheaf F hlin

theorem nativeActualSchemeStalkPointProductModules_presheaf (I : NativeActualSchemeStalkModuleFamily X) :
    (nativeActualSchemeStalkPointProductModules I).presheaf =
      nativeActualSchemePointProductPresheaf (nativeActualSchemeStalkPointGroups I) := rfl

#print axioms nativeActualSchemeStalkPointProductModules
#print axioms nativeActualSchemeStalkPointProductModules_presheaf
end HigherReconstruction.D5ActualAffine
end
