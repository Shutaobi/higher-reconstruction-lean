import D5ActualSchemeIsoAppRingEquiv
import D5ActualPullbackSectionsNatural
import D5ActualStructureModuleUnitNormalization

/-! Compare the additive structure sections using the componentwise
actual ring isomorphisms of the given scheme identification. Their
naturality is the actual structure-sheaf naturality of its inverse. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X Y : Scheme.{u}}

def nativeActualStructureSectionsIsoAlongIso (ε : X ≅ Y) :
    (nativeStructureModule X).val.presheaf ≅
      nativeActualSectionsOnPreimages ε.inv (nativeStructureModule Y) := by
  let G := (TopologicalSpace.Opens.map ε.inv.base).op
  let components (W : X.Opensᵒᵖ) :
      (nativeStructureModule X).val.presheaf.obj W ≅
        (nativeActualSectionsOnPreimages ε.inv (nativeStructureModule Y)).obj W := by
    let E := nativeActualIsoAppRingEquiv ε W.unop
    refine ⟨AddCommGrpCat.ofHom E.toAddMonoidHom, AddCommGrpCat.ofHom E.symm.toAddMonoidHom, ?_, ?_⟩
    · ext x
      exact E.symm_apply_apply x
    · ext y
      exact E.apply_symm_apply y
  refine NatIso.ofComponents components ?_
  intro W V f
  ext x
  change (ε.inv.app V.unop).hom ((X.presheaf.map f).hom x) =
    (Y.presheaf.map (G.map f)).hom ((ε.inv.app W.unop).hom x)
  exact DFunLike.congr_fun (congrArg (fun k => k.hom) (ε.inv.naturality f)) x

theorem nativeActualStructureSectionsIsoAlongIso_hom_reads
    (ε : X ≅ Y) (W : X.Opens) (a : chartRing W) :
    (nativeActualStructureSectionsIsoAlongIso ε).hom.app (op W) a =
      nativeActualIsoAppRingEquiv ε W a := rfl

theorem nativeActualStructureSectionsIsoAlongIso_inv_reads
    (ε : X ≅ Y) (W : X.Opens) (a : chartRing (ε.inv ⁻¹ᵁ W)) :
    (nativeActualStructureSectionsIsoAlongIso ε).inv.app (op W) a =
      (nativeActualIsoAppRingEquiv ε W).symm a := rfl

#print axioms nativeActualStructureSectionsIsoAlongIso
#print axioms nativeActualStructureSectionsIsoAlongIso_hom_reads
#print axioms nativeActualStructureSectionsIsoAlongIso_inv_reads
end HigherReconstruction.D5ActualAffine
end
