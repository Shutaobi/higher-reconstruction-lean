import D5ActualMeetCoefficientModuleMap

/-! On the actual meet coefficient sheaves apply a morphism on each
original intersected open. This preserves exactly the identities,
binary sums and compositions used in a marked local retract. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
universe u

variable {X : Scheme.{u}} (W : X.Opens)
variable {M N P : X.Modules}

theorem nativeActualMeetCoefficientModuleMap_id (T : X.Modules) :
    nativeActualMeetCoefficientModuleMap W (𝟙 T) = 𝟙 (nativeActualMeetCoefficientSheaf W T) := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  apply ConcreteCategory.hom_ext
  intro x
  rfl

theorem nativeActualMeetCoefficientModuleMap_comp (f : M ⟶ N) (g : N ⟶ P) :
    nativeActualMeetCoefficientModuleMap W (f ≫ g) =
      nativeActualMeetCoefficientModuleMap W f ≫ nativeActualMeetCoefficientModuleMap W g := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  apply ConcreteCategory.hom_ext
  intro x
  rfl

theorem nativeActualMeetCoefficientModuleMap_add (f g : M ⟶ N) :
    nativeActualMeetCoefficientModuleMap W (f + g) =
      nativeActualMeetCoefficientModuleMap W f + nativeActualMeetCoefficientModuleMap W g := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  apply ConcreteCategory.hom_ext
  intro x
  rfl

#print axioms nativeActualMeetCoefficientModuleMap_id
#print axioms nativeActualMeetCoefficientModuleMap_comp
#print axioms nativeActualMeetCoefficientModuleMap_add
end HigherReconstruction.D5ActualAffine
end
