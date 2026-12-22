import D5ActualRelativeSectionUnit
import Mathlib.Topology.Sheaves.Functors

/-! The actual direct image as a sheaf of modules, using only the
already available topological direct image of abelian sheaves.
The scalar restriction on every open is the genuine scheme map
`g.app W`, with its naturality, not an independent model. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X Y : Scheme.{u}}

def nativeActualModuleDirectImage (g : Y ⟶ X) (M : Y.Modules) : X.Modules := by
  let G := (TopologicalSpace.Opens.map g.base).op
  let F := nativeActualSectionsOnPreimages g M
  letI (W : X.Opensᵒᵖ) : Module (X.ringCatSheaf.val.obj W) (F.obj W) :=
    show Module (X.ringCatSheaf.val.obj W) (chartSections (g ⁻¹ᵁ W.unop) M) from
      Module.compHom (chartSections (g ⁻¹ᵁ W.unop) M) (g.app W.unop).hom
  have hlin ⦃U V : X.Opensᵒᵖ⦄ (f : U ⟶ V) (r : X.ringCatSheaf.val.obj U) (x : F.obj U) :
      F.map f (r • x) = (X.ringCatSheaf.val.map f).hom r • F.map f x := by
    have h : (g.app V.unop).hom ((X.presheaf.map f).hom r) =
        (Y.presheaf.map (G.map f)).hom ((g.app U.unop).hom r) :=
      DFunLike.congr_fun (congrArg (fun k => k.hom) (g.naturality f)) r
    let z : chartSections (g ⁻¹ᵁ U.unop) M := x
    change M.val.map (G.map f) (((g.app U.unop).hom r) • z) =
      (g.app V.unop).hom ((X.presheaf.map f).hom r) • M.val.map (G.map f) z
    rw [h]
    exact M.val.map_smul (G.map f) ((g.app U.unop).hom r) z
  refine ⟨PresheafOfModules.ofPresheaf F hlin, ?_⟩
  change TopCat.Presheaf.IsSheaf F
  exact TopCat.Sheaf.pushforward_sheaf_of_sheaf g.base M.isSheaf

theorem nativeActualModuleDirectImage_sections (g : Y ⟶ X) (M : Y.Modules) :
    (nativeActualModuleDirectImage g M).val.presheaf = nativeActualSectionsOnPreimages g M :=
  rfl

#print axioms nativeActualModuleDirectImage
#print axioms nativeActualModuleDirectImage_sections
end HigherReconstruction.D5ActualAffine
end
