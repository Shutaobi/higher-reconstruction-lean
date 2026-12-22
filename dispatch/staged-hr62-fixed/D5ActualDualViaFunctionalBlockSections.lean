import D5ActualDualViaFunctionalBlock
import D5ActualModuleKernelSectionLinearEquiv

/-! Sections of the constructed native dual are the actual local
morphisms to the original structure coefficient, on the same
meet. No affine or global comparison is inferred at this step. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
universe u
variable {X : Scheme.{u}} (T : X.Modules) (W : X.Opens)

theorem nativeActualFunctionalBlockKernelMap_sections
    (z : chartSections W (nativeActualMeetEndModuleSheaf (nativeActualFunctionalBlockAmbient T))) :
    ((nativeActualFunctionalBlockKernelMap T).val.app (op W) z :
      End (nativeActualMeetCoefficientSheaf W (nativeActualFunctionalBlockAmbient T))) =
        z - nativeActualMeetFunctionalBlockProject T W z := by
  change z - ((nativeActualFunctionalBlockProjectMorphism T).val.app (op W) z :
      End (nativeActualMeetCoefficientSheaf W (nativeActualFunctionalBlockAmbient T))) =
        z - nativeActualMeetFunctionalBlockProject T W z
  exact congrArg (fun y : End (nativeActualMeetCoefficientSheaf W (nativeActualFunctionalBlockAmbient T)) =>
    z - y) (nativeActualFunctionalBlockProjectMorphism_sections T W z)

def nativeActualDualSectionFixedBlock :
    chartSections W (nativeActualDualViaFunctionalBlock T) ≃
      {g : End (nativeActualMeetCoefficientSheaf W (nativeActualFunctionalBlockAmbient T)) //
        nativeActualMeetFunctionalBlockProject T W g = g} := by
  let f := nativeActualFunctionalBlockKernelMap T
  let E := nativeActualModuleKernel_sectionEquiv f W
  let k : LinearMap.ker (f.val.app (op W)).hom ≃
      {g : End (nativeActualMeetCoefficientSheaf W (nativeActualFunctionalBlockAmbient T)) //
        nativeActualMeetFunctionalBlockProject T W g = g} :=
    { toFun := fun a => ⟨a.val, (sub_eq_zero.mp
        ((nativeActualFunctionalBlockKernelMap_sections T W a.val).symm.trans a.property)).symm⟩
      invFun := fun a => ⟨a.val, (nativeActualFunctionalBlockKernelMap_sections T W a.val).trans
        (sub_eq_zero.mpr a.property.symm)⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  exact E.toEquiv.trans k

def nativeActualDualSectionMeetHom :
    chartSections W (nativeActualDualViaFunctionalBlock T) ≃ NativeActualMeetFunctionalHom T W :=
  (nativeActualDualSectionFixedBlock T W).trans (nativeActualMeetFunctionalFixedBlock T W)

theorem nativeActualDualSectionFixedBlock_reads
    (x : chartSections W (nativeActualDualViaFunctionalBlock T)) :
    (nativeActualDualSectionFixedBlock T W x).val =
      (kernel.ι (nativeActualFunctionalBlockKernelMap T)).val.app (op W) x :=
  rfl

#print axioms nativeActualFunctionalBlockKernelMap_sections
#print axioms nativeActualDualSectionMeetHom
#print axioms nativeActualDualSectionFixedBlock_reads
end HigherReconstruction.D5ActualAffine
end
