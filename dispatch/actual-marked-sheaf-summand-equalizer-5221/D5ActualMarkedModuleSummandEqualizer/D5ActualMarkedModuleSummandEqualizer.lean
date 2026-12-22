import D5ActualRelativeSectionUnitMarkedSummand
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-! An actual idempotent of the chosen scheme module determines an
actual marked scheme submodule. This uses its own equalizer in
Scheme.Modules, rather than requiring a new choice of a summand. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualMarkedModuleSummand
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
variable {X : Scheme.{u}} {T : X.Modules}

def ofActualIdempotent (e : End T) (he : e ≫ e = e) :
    NativeActualMarkedModuleSummand T e := by
  letI : HasEqualizer e (𝟙 T) := inferInstance
  let U := equalizer e (𝟙 T)
  let j : U ⟶ T := equalizer.ι e (𝟙 T)
  have hs : e ≫ e = e ≫ 𝟙 T := he.trans (Category.comp_id e).symm
  let p : T ⟶ U := equalizer.lift e hs
  have hm : p ≫ j = e := equalizer.lift_ι e hs
  refine ⟨U, j, p, ?_, hm⟩
  apply equalizer.hom_ext (f := e) (g := 𝟙 T)
  change (j ≫ p) ≫ j = (𝟙 U) ≫ j
  rw [Category.assoc, hm, Category.id_comp]
  exact (equalizer.condition e (𝟙 T)).trans (Category.comp_id j)

#print axioms ofActualIdempotent
end HigherReconstruction.D5ActualAffine.NativeActualMarkedModuleSummand
end
