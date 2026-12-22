import D5ActualAtlasSectionsRestriction
import Mathlib.Topology.Sheaves.Stalks

/-! On the actual scheme opens, first multiply by the actual
structure section, or first restrict both factors: their germs
are the same. The stalk of the module is still its original
additive stalk, before constructing its module action. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}}

theorem nativeActualSchemeModuleGerm_smul_restrict
    (M : X.Modules) {U V : X.Opens} (i : V ⟶ U) (x : X) (hx : x ∈ V)
    (r : chartRing U) (z : chartSections U M) :
    TopCat.Presheaf.germ M.val.presheaf V x hx
      (((X.presheaf.map i.op).hom r : chartRing V) •
        (M.val.presheaf.map i.op z : chartSections V M)) =
      TopCat.Presheaf.germ M.val.presheaf U x (leOfHom i hx) (r • z) := by
  let F := M.val.presheaf
  let s : chartRing V := (X.presheaf.map i.op).hom r
  have h : F.map i.op (r • z) = s • (F.map i.op z : chartSections V M) :=
    M.val.map_smul i.op r z
  exact (congrArg (fun t : chartSections V M => TopCat.Presheaf.germ F V x hx t) h.symm).trans
    (TopCat.Presheaf.germ_res_apply F i x hx (r • z))

#print axioms nativeActualSchemeModuleGerm_smul_restrict
end HigherReconstruction.D5ActualAffine
end
