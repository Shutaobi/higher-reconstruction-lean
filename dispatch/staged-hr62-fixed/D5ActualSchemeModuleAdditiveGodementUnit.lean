import D5ActualSchemePointProductPresheaf
import D5ActualSchemeModuleStalkAddMap
import Mathlib.Algebra.Category.Grp.FilteredColimits

/-! The canonical first additive Godement map on the actual underlying
abelian sheaf of an X-module: at W take the genuine germ at each point
of W. No structure on an additive stalk as an O_x-module is selected. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}}

abbrev nativeActualSchemeModuleAdditiveGodement (M : X.Modules) : X.Opensᵒᵖ ⥤ AddCommGrpCat.{u} :=
  nativeActualSchemePointProductPresheaf (nativeActualSchemeModuleUnderlyingStalk M)

def nativeActualSchemeModuleAdditiveGodementUnit (M : X.Modules) :
    M.val.presheaf ⟶ nativeActualSchemeModuleAdditiveGodement M where
  app V := AddCommGrpCat.ofHom
    { toFun := fun z x => TopCat.Presheaf.germ M.val.presheaf V.unop x.val x.property z
      map_zero' := by
        funext x
        exact map_zero (TopCat.Presheaf.germ M.val.presheaf V.unop x.val x.property)
      map_add' := by
        intro z w
        funext x
        exact map_add (TopCat.Presheaf.germ M.val.presheaf V.unop x.val x.property) z w }
  naturality V W f := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro z
    funext x
    change TopCat.Presheaf.germ M.val.presheaf W.unop x.val x.property
        (M.val.presheaf.map f z) =
      TopCat.Presheaf.germ M.val.presheaf V.unop x.val (leOfHom f.unop x.property) z
    exact TopCat.Presheaf.germ_res_apply' M.val.presheaf f x.val x.property z

theorem nativeActualSchemeModuleAdditiveGodementUnit_read (M : X.Modules)
    (V : X.Opens) (z : chartSections V M) (x : {x : X // x ∈ V}) :
    ((nativeActualSchemeModuleAdditiveGodementUnit M).app (op V) z :
      NativeActualSchemePointProductSections (nativeActualSchemeModuleUnderlyingStalk M) V) x =
      TopCat.Presheaf.germ M.val.presheaf V x.val x.property z := rfl

theorem nativeActualSchemeModuleAdditiveGodementUnit_app_injective (M : X.Modules) (V : X.Opens) :
    Function.Injective (fun z : chartSections V M =>
      (nativeActualSchemeModuleAdditiveGodementUnit M).app (op V) z) := by
  let F : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of X) := ⟨M.val.presheaf, M.isSheaf⟩
  intro z w e
  apply TopCat.Presheaf.section_ext F V z w
  intro x hx
  let A := NativeActualSchemePointProductSections (nativeActualSchemeModuleUnderlyingStalk M) V
  have h := congrArg (fun r : A => r ⟨x, hx⟩) e
  exact (nativeActualSchemeModuleAdditiveGodementUnit_read M V z ⟨x, hx⟩).symm.trans
    (h.trans (nativeActualSchemeModuleAdditiveGodementUnit_read M V w ⟨x, hx⟩))

#print axioms nativeActualSchemeModuleAdditiveGodementUnit
#print axioms nativeActualSchemeModuleAdditiveGodementUnit_read
#print axioms nativeActualSchemeModuleAdditiveGodementUnit_app_injective
end HigherReconstruction.D5ActualAffine
end
