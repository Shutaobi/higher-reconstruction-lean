import D5ActualAtlasSectionsRestriction
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! The ordinary sheaf condition on the underlying abelian-group
sheaf of the actual scheme module. All sections and all restriction
maps are those of the given module, over the named opens, including
opens smaller than the original finite atlas. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u v

abbrev nativeActualModuleUnderlyingTopSheaf {X : Scheme.{u}} (T : X.Modules) :
    TopCat.Sheaf AddCommGrpCat.{u} X :=
  ⟨T.val.presheaf, T.isSheaf⟩

variable {X : Scheme.{u}} (T : X.Modules)
variable {I : Type v} (U : I → X.Opens) (W : X.Opens) (inc : ∀ i, U i ≤ W)
variable (cover : W ≤ ⨆ i, U i)

include cover in
theorem nativeActualModuleSections_glue_unique
    (s : ∀ i, chartSections (U i) T)
    (compatible : ∀ i j, nativeActualSectionsRestriction (U i) (U i ⊓ U j) inf_le_left T (s i) =
      nativeActualSectionsRestriction (U j) (U i ⊓ U j) inf_le_right T (s j)) :
    ∃! x : chartSections W T, ∀ i, nativeActualSectionsRestriction W (U i) (inc i) T x = s i := by
  let F := nativeActualModuleUnderlyingTopSheaf T
  have hc : TopCat.Presheaf.IsCompatible F.1 U s := by
    intro i j
    exact compatible i j
  exact F.existsUnique_gluing' U W (fun i => homOfLE (inc i)) cover s hc

include cover in
theorem nativeActualModuleSections_eq_of_restrictions (x y : chartSections W T)
    (read : ∀ i, nativeActualSectionsRestriction W (U i) (inc i) T x =
      nativeActualSectionsRestriction W (U i) (inc i) T y) : x = y :=
  (nativeActualModuleUnderlyingTopSheaf T).eq_of_locally_eq' U W
    (fun i => homOfLE (inc i)) cover x y read

#print axioms nativeActualModuleSections_glue_unique
#print axioms nativeActualModuleSections_eq_of_restrictions
end HigherReconstruction.D5ActualAffine
end
