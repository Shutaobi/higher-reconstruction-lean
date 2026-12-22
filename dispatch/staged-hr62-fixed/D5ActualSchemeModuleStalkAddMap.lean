import D5ActualAtlasSectionsRestriction
import Mathlib.Topology.Sheaves.Stalks

/-! The functorial map on the original additive stalk of a module
sheaf. Exact germ evaluation uses the real presheaf morphism, not a
pointwise chosen map. The upgrade to stalk-ring linearity is separate. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {M N : X.Modules}

abbrev nativeActualSchemeModuleUnderlyingStalk (M : X.Modules) (x : X) :
    AddCommGrpCat.{u} := TopCat.Presheaf.stalk M.val.presheaf x

abbrev nativeActualSchemeModuleUnderlyingPresheafMap (f : M ⟶ N) :
    M.val.presheaf ⟶ N.val.presheaf :=
  (PresheafOfModules.toPresheaf X.ringCatSheaf.val).map f.val

def nativeActualSchemeModuleStalkAddMap (f : M ⟶ N) (x : X) :
    nativeActualSchemeModuleUnderlyingStalk M x ⟶ nativeActualSchemeModuleUnderlyingStalk N x :=
  (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (X := TopCat.of X) x).map
    (nativeActualSchemeModuleUnderlyingPresheafMap f)

theorem nativeActualSchemeModuleStalkAddMap_germ (f : M ⟶ N)
    {V : X.Opens} {x : X} (hx : x ∈ V) (m : chartSections V M) :
    nativeActualSchemeModuleStalkAddMap f x (TopCat.Presheaf.germ M.val.presheaf V x hx m) =
      TopCat.Presheaf.germ N.val.presheaf V x hx (f.val.app (op V) m) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply V x hx
    (nativeActualSchemeModuleUnderlyingPresheafMap f) m

#print axioms nativeActualSchemeModuleUnderlyingStalk
#print axioms nativeActualSchemeModuleUnderlyingPresheafMap
#print axioms nativeActualSchemeModuleStalkAddMap
#print axioms nativeActualSchemeModuleStalkAddMap_germ
end HigherReconstruction.D5ActualAffine
end
