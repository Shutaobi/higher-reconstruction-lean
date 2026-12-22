import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.CategoryTheory.Preadditive.Basic

/-! The image of a specified idempotent in the actual module-sheaf
category, using its literal kernel of 1−e. The two maps split that
exact e rather than choosing a summand with an abstract rank. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
variable {X : Scheme.{u}} {T : X.Modules}

abbrev nativeActualModuleFixedSummand (e : T ⟶ T) : X.Modules :=
  kernel ((𝟙 T : T ⟶ T) - e)

abbrev nativeActualModuleFixedInclusion (e : T ⟶ T) :
    nativeActualModuleFixedSummand e ⟶ T :=
  kernel.ι ((𝟙 T : T ⟶ T) - e)

theorem nativeActualModuleFixedInclusion_reads (e : T ⟶ T) :
    nativeActualModuleFixedInclusion e ≫ e = nativeActualModuleFixedInclusion e := by
  have h := kernel.condition ((𝟙 T : T ⟶ T) - e)
  rw [Preadditive.comp_sub, Category.comp_id] at h
  exact (sub_eq_zero.mp h).symm

def nativeActualModuleFixedProjection (e : T ⟶ T) (idem : e ≫ e = e) :
    T ⟶ nativeActualModuleFixedSummand e :=
  kernel.lift ((𝟙 T : T ⟶ T) - e) e (by rw [Preadditive.comp_sub, Category.comp_id, idem, sub_self])

theorem nativeActualModuleFixedProjection_projector (e : T ⟶ T) (idem : e ≫ e = e) :
    nativeActualModuleFixedProjection e idem ≫ nativeActualModuleFixedInclusion e = e :=
  kernel.lift_ι _ _ _

theorem nativeActualModuleFixedInclusion_split (e : T ⟶ T) (idem : e ≫ e = e) :
    nativeActualModuleFixedInclusion e ≫ nativeActualModuleFixedProjection e idem =
      𝟙 (nativeActualModuleFixedSummand e) := by
  letI : Mono (nativeActualModuleFixedInclusion e) :=
    show Mono (kernel.ι ((𝟙 T : T ⟶ T) - e)) from inferInstance
  apply (cancel_mono (nativeActualModuleFixedInclusion e)).mp
  rw [Category.assoc, nativeActualModuleFixedProjection_projector,
    nativeActualModuleFixedInclusion_reads, Category.id_comp]

#print axioms nativeActualModuleFixedInclusion_reads
#print axioms nativeActualModuleFixedProjection_projector
#print axioms nativeActualModuleFixedInclusion_split
end HigherReconstruction.D5ActualAffine
end
