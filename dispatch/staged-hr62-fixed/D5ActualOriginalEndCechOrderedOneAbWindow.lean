import D5ActualOriginalEndCechOrderedCategoricalCohomologyOne
import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
import Mathlib.Algebra.Homology.ShortComplex.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Adjunction.Limits

/-! The actual ordered Cech degree-one window in Ab, via the existing
equivalence from integer modules. The literal boundary lift uses the
actual kernel projection. This is the ordinary window, not RΓ. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)

local notation "O" => NativeD5OriginalEndCechOrderedSlots K T
local notation "d" => nativeD5OriginalEndCechOrderedDifferentialLinear K T

abbrev nativeD5OriginalOrderedCechForgetZ : ModuleCat.{u} ℤ ⥤ AddCommGrpCat.{u} :=
  forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}

def nativeD5OriginalEndCechOrderedOneLinearWindow : ShortComplex (ModuleCat.{u} ℤ) where
  X₁ := ModuleCat.of ℤ (O 0)
  X₂ := ModuleCat.of ℤ (O 1)
  X₃ := ModuleCat.of ℤ (O 2)
  f := ModuleCat.ofHom (d 0)
  g := nativeD5OriginalEndCechOrderedOutOneArrow K T
  zero := ModuleCat.hom_ext (LinearMap.ext (nativeD5OriginalEndCechOrderedSquareAtOne K T))

def nativeD5OriginalEndCechOrderedOneAbWindow : ShortComplex AddCommGrpCat.{u} :=
  (nativeD5OriginalEndCechOrderedOneLinearWindow K T).map nativeD5OriginalOrderedCechForgetZ

def nativeD5OriginalEndCechOrderedOneAbKernelLimit :
    IsLimit ((ModuleCat.kernelCone (nativeD5OriginalEndCechOrderedOutOneArrow K T)).map
      nativeD5OriginalOrderedCechForgetZ) :=
  KernelFork.mapIsLimit (nativeD5OriginalEndCechOrderedKernelOneLimit K T)
    nativeD5OriginalOrderedCechForgetZ

theorem nativeD5OriginalEndCechOrderedOneBoundaryFactor :
    nativeD5OriginalEndCechOrderedIntoCyclesOneArrow K T ≫
        (ModuleCat.kernelCone (nativeD5OriginalEndCechOrderedOutOneArrow K T)).ι =
      (nativeD5OriginalEndCechOrderedOneLinearWindow K T).f :=
  ModuleCat.hom_ext (LinearMap.ext (nativeD5OriginalEndCechOrderedBoundaryToCyclesOne_val K T))

theorem nativeD5OriginalEndCechOrderedOneAbBoundaryFactor :
    nativeD5OriginalOrderedCechForgetZ.map (nativeD5OriginalEndCechOrderedIntoCyclesOneArrow K T) ≫
        ((ModuleCat.kernelCone (nativeD5OriginalEndCechOrderedOutOneArrow K T)).map
          nativeD5OriginalOrderedCechForgetZ).ι =
      (nativeD5OriginalEndCechOrderedOneAbWindow K T).f := by
  let F : ModuleCat.{u} ℤ ⥤ AddCommGrpCat.{u} := nativeD5OriginalOrderedCechForgetZ
  change F.map (nativeD5OriginalEndCechOrderedIntoCyclesOneArrow K T) ≫
      F.map (ModuleCat.kernelCone (nativeD5OriginalEndCechOrderedOutOneArrow K T)).ι =
    F.map (nativeD5OriginalEndCechOrderedOneLinearWindow K T).f
  rw [← F.map_comp, nativeD5OriginalEndCechOrderedOneBoundaryFactor]

#print axioms nativeD5OriginalEndCechOrderedOneLinearWindow
#print axioms nativeD5OriginalEndCechOrderedOneAbWindow
#print axioms nativeD5OriginalEndCechOrderedOneAbKernelLimit
#print axioms nativeD5OriginalEndCechOrderedOneBoundaryFactor
#print axioms nativeD5OriginalEndCechOrderedOneAbBoundaryFactor
end HigherReconstruction.D5ActualAffine
end
