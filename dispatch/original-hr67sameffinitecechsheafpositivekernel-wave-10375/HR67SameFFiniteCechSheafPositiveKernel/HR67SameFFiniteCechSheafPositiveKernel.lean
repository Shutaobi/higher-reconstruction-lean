import HigherReconstruction.HR67SameFFiniteStructureCechSourceDifferentialSquare
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.Algebra.Category.ModuleCat.Kernels

/-! Factor the actual original Čech boundary through its next kernel
on X, using the original upstairs square-zero identity. Evaluation
preserves this actual kernel, hence its inclusion on any W is
injective. This construction does not use the local primitive. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
universe u
variable (X : Scheme.{u}) [CompactSpace X] (n : ℕ)

def nativeSameFFiniteCechSheafBoundaryToPositiveKernel :
    nativeSameFFiniteStructureCechSheafCochains X n ⟶
      kernel (nativeSameFFiniteStructureCechSheafDifferential X (n + 1)) :=
  kernel.lift _ (nativeSameFFiniteStructureCechSheafDifferential X n)
    (nativeSameFFiniteStructureCechSourceDifferential_square X n)

theorem nativeSameFFiniteCechSheafBoundaryToPositiveKernel_ι :
    nativeSameFFiniteCechSheafBoundaryToPositiveKernel X n ≫
        kernel.ι (nativeSameFFiniteStructureCechSheafDifferential X (n + 1)) =
      nativeSameFFiniteStructureCechSheafDifferential X n :=
  kernel.lift_ι _ _ _

theorem nativeSameFFiniteCechSheafPositiveKernel_ι_app_injective (W : X.Opens) :
    Function.Injective
      (((kernel.ι (nativeSameFFiniteStructureCechSheafDifferential X (n + 1))).val.app
        (op W)).hom) := by
  let d := nativeSameFFiniteStructureCechSheafDifferential X (n + 1)
  let G : X.Modules ⥤ ModuleCat.{u} (X.ringCatSheaf.val.obj (op W)) :=
    SheafOfModules.evaluation X.ringCatSheaf (op W)
  letI : G.Additive := inferInstanceAs
    ((SheafOfModules.forget X.ringCatSheaf ⋙
      PresheafOfModules.evaluation X.ringCatSheaf.val (op W)).Additive)
  letI : PreservesFiniteLimits G := inferInstanceAs
    (PreservesFiniteLimits (SheafOfModules.evaluation X.ringCatSheaf (op W)))
  let C : KernelFork (G.map d) := KernelFork.ofι (G.map (kernel.ι d)) (by
    rw [← G.map_comp, kernel.condition, G.map_zero])
  let P : IsLimit C := isLimitOfHasKernelOfPreservesLimit G d
  exact (ModuleCat.mono_iff_injective C.ι).mp (Fork.IsLimit.mono P)

#print axioms nativeSameFFiniteCechSheafBoundaryToPositiveKernel_ι
#print axioms nativeSameFFiniteCechSheafPositiveKernel_ι_app_injective
end HigherReconstruction.D5ActualAffine
end
