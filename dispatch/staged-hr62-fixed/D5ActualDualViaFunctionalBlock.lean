import D5ActualMeetFunctionalFixedBlock
import D5ActualMeetEndSandwichMorph
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits

/-! The dual partner is an actual module sheaf: the fixed block of
End(O × T), with the chosen canonical O factor. No dual comparison
is supplied as a new independent bundle. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
universe u
variable {X : Scheme.{u}} (T : X.Modules)

def nativeActualFunctionalBlockProjectMorphism :
    nativeActualMeetEndModuleSheaf (nativeActualFunctionalBlockAmbient T) ⟶
      nativeActualMeetEndModuleSheaf (nativeActualFunctionalBlockAmbient T) :=
  nativeActualMeetEndSandwichMorph
    ((Limits.prod.fst : nativeActualFunctionalBlockAmbient T ⟶ nativeStructureModule X) ≫
      nativeActualFunctionalBlockUnitInclusion T)
    ((Limits.prod.snd : nativeActualFunctionalBlockAmbient T ⟶ T) ≫
      nativeActualFunctionalBlockBundleInclusion T)

theorem nativeActualFunctionalBlockProjectMorphism_sections (W : X.Opens)
    (z : chartSections W (nativeActualMeetEndModuleSheaf (nativeActualFunctionalBlockAmbient T))) :
    ((nativeActualFunctionalBlockProjectMorphism T).val.app (op W) z :
        End (nativeActualMeetCoefficientSheaf W (nativeActualFunctionalBlockAmbient T))) =
      nativeActualMeetFunctionalBlockProject T W z := by
  unfold nativeActualFunctionalBlockProjectMorphism
  rw [nativeActualMeetEndSandwichMorph_sections, nativeActualMeetEndSandwichLinear_apply]
  simp only [nativeActualMeetFunctionalBlockProject, nativeActualMeetFunctionalIntoBlock,
    nativeActualMeetFunctionalOutOfBlock, nativeActualMeetCoefficientModuleMap_comp,
    CategoryTheory.End.mul_def, Category.assoc]

def nativeActualFunctionalBlockKernelMap :
    nativeActualMeetEndModuleSheaf (nativeActualFunctionalBlockAmbient T) ⟶
      nativeActualMeetEndModuleSheaf (nativeActualFunctionalBlockAmbient T) :=
  𝟙 _ - nativeActualFunctionalBlockProjectMorphism T

abbrev nativeActualDualViaFunctionalBlock : X.Modules :=
  kernel (nativeActualFunctionalBlockKernelMap T)

#print axioms nativeActualFunctionalBlockProjectMorphism_sections
#print axioms nativeActualDualViaFunctionalBlock
end HigherReconstruction.D5ActualAffine
end
