import D5ActualSchemeModuleGermScalarRestriction
import D5ActualSchemeModuleGermCommonRefinement

/-! The germ of scalar multiplication is independent of both
local representatives, on the same actual ring and module stalks.
This is not yet the full module instance on that stalk. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}}

theorem nativeActualSchemeModuleGerm_smul_independent
    (M : X.Modules) (x : X) {U V : X.Opens} (hxU : x ∈ U) (hxV : x ∈ V)
    (r : chartRing U) (s : chartRing V) (z : chartSections U M) (w : chartSections V M)
    (hr : X.presheaf.germ U x hxU r = X.presheaf.germ V x hxV s)
    (hz : TopCat.Presheaf.germ M.val.presheaf U x hxU z = TopCat.Presheaf.germ M.val.presheaf V x hxV w) :
    TopCat.Presheaf.germ M.val.presheaf U x hxU (r • z) = TopCat.Presheaf.germ M.val.presheaf V x hxV (s • w) := by
  obtain ⟨W, hx, f, g, hR, hM⟩ :=
    nativeActualSchemeModuleGerm_commonRefinement M x hxU hxV r s z w hr hz
  let F := M.val.presheaf
  let O := X.presheaf
  have hu : TopCat.Presheaf.germ F W x hx ((O.map f).hom r • F.map f z) = TopCat.Presheaf.germ F U x hxU (r • z) :=
    nativeActualSchemeModuleGerm_smul_restrict M f.unop x hx r z
  have hv : TopCat.Presheaf.germ F W x hx ((O.map g).hom s • F.map g w) = TopCat.Presheaf.germ F V x hxV (s • w) :=
    nativeActualSchemeModuleGerm_smul_restrict M g.unop x hx s w
  have hm : ((O.map f).hom r • F.map f z : chartSections W M) =
      (O.map g).hom s • F.map g w :=
    congrArg₂ (fun a : chartRing W => fun t : chartSections W M => a • t) hR hM
  exact hu.symm.trans ((congrArg (fun t : chartSections W M => TopCat.Presheaf.germ F W x hx t) hm).trans hv)

#print axioms nativeActualSchemeModuleGerm_smul_independent
end HigherReconstruction.D5ActualAffine
end
