import D5ActualAtlasSectionsRestriction
import Mathlib.Topology.Sheaves.Stalks

/-! Compatibility of the existing section scalar action with the
restriction defining the original additive germ. The two chart-module
dictionaries are fixed before passing the expressions to the germ. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}}

private abbrev germChartSMul (M : X.Modules) (V : X.Opens) :
    chartRing V → chartSections V M → chartSections V M :=
  @SMul.smul (chartRing V) (chartSections V M)
    (inferInstanceAs (SMul (chartRing V) (chartSections V M)))

theorem nativeActualSchemeModuleGerm_smul_restrict
    (M : X.Modules) {U V : X.Opens} (i : V ⟶ U) (x : X) (hx : x ∈ V)
    (r : chartRing U) (z : chartSections U M) :
    TopCat.Presheaf.germ M.val.presheaf V x hx
      (germChartSMul M V ((X.presheaf.map i.op).hom r) (M.val.presheaf.map i.op z)) =
      TopCat.Presheaf.germ M.val.presheaf U x (leOfHom i hx) (germChartSMul M U r z) := by
  let F := M.val.presheaf
  let a : chartSections U M →+ chartSections V M := (F.map i.op).hom
  have h : a (germChartSMul M U r z) =
      germChartSMul M V ((X.presheaf.map i.op).hom r) (a z) :=
    M.val.map_smul i.op r z
  exact (congrArg (fun t : chartSections V M => TopCat.Presheaf.germ F V x hx t) h.symm).trans
    (TopCat.Presheaf.germ_res_apply F i x hx (germChartSMul M U r z))

#print axioms nativeActualSchemeModuleGerm_smul_restrict
end HigherReconstruction.D5ActualAffine
end
