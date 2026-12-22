import D5ActualModuleIdempotentFixedSummand
import D5ActualMeetCoefficientModuleMap

/-! Meeting the actual fixed summand with W preserves its genuine
splitting on the nose. Both claims are evaluated at the same V∩W
on the original sheaves; no preservation of arbitrary limits or
external faithfulness is required. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
universe u
variable {X : Scheme.{u}} {T : X.Modules}

theorem nativeActualMeetFixedSummand_split (W : X.Opens)
    (e : T ⟶ T) (he : e ≫ e = e) :
    nativeActualMeetCoefficientModuleMap W (nativeActualModuleFixedInclusion e) ≫
        nativeActualMeetCoefficientModuleMap W (nativeActualModuleFixedProjection e he) =
      𝟙 (nativeActualMeetCoefficientSheaf W (nativeActualModuleFixedSummand e)) := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  apply ConcreteCategory.hom_ext
  intro x
  let L := nativeActualModuleFixedSummand e
  exact congrArg (fun f : L ⟶ L => f.val.app (op (V.unop ⊓ W)) x)
    (nativeActualModuleFixedInclusion_split e he)

theorem nativeActualMeetFixedSummand_projector (W : X.Opens)
    (e : T ⟶ T) (he : e ≫ e = e) :
    nativeActualMeetCoefficientModuleMap W (nativeActualModuleFixedProjection e he) ≫
        nativeActualMeetCoefficientModuleMap W (nativeActualModuleFixedInclusion e) =
      nativeActualMeetCoefficientModuleMap W e := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  apply ConcreteCategory.hom_ext
  intro x
  exact congrArg (fun f : T ⟶ T => f.val.app (op (V.unop ⊓ W)) x)
    (nativeActualModuleFixedProjection_projector e he)

#print axioms nativeActualMeetFixedSummand_split
#print axioms nativeActualMeetFixedSummand_projector
end HigherReconstruction.D5ActualAffine
end
