import HigherReconstruction.HR67SameFFiniteStructureCechSheafDeltaOneDeltaZero
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.Algebra.Category.ModuleCat.Kernels

/-! The actual degree-zero Čech map factors through the genuine kernel
of its degree-one map in X.Modules. Evaluation on any original open W
identifies this kernel with the concrete linear-map kernel, so its
inclusion on sections is injective. No local-exactness input is needed
for either of these statements. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
universe u

variable (X : Scheme.{u}) [CompactSpace X]

def nativeSameFFiniteCechSheafBoundaryToOneKernel :
    nativeSameFFiniteStructureCechSheafCochains X 0 ⟶
      kernel (nativeSameFFiniteStructureCechSheafDifferential X 1) :=
  kernel.lift _ (nativeSameFFiniteStructureCechSheafDifferential X 0)
    (nativeSameFFiniteStructureCechSheafDeltaOneDeltaZero X)

theorem nativeSameFFiniteCechSheafBoundaryToOneKernel_ι :
    nativeSameFFiniteCechSheafBoundaryToOneKernel X ≫
        kernel.ι (nativeSameFFiniteStructureCechSheafDifferential X 1) =
      nativeSameFFiniteStructureCechSheafDifferential X 0 :=
  kernel.lift_ι _ _ _

theorem nativeSameFFiniteCechSheafOneKernel_ι_app_injective (W : X.Opens) :
    Function.Injective
      (((kernel.ι (nativeSameFFiniteStructureCechSheafDifferential X 1)).val.app (op W)).hom) := by
  let d := nativeSameFFiniteStructureCechSheafDifferential X 1
  let G : X.Modules ⥤ ModuleCat.{u} (X.ringCatSheaf.val.obj (op W)) :=
    SheafOfModules.evaluation X.ringCatSheaf (op W)
  letI : G.Additive := inferInstanceAs
    ((SheafOfModules.forget X.ringCatSheaf ⋙
      PresheafOfModules.evaluation X.ringCatSheaf.val (op W)).Additive)
  letI : PreservesFiniteLimits G := inferInstanceAs
    (PreservesFiniteLimits (SheafOfModules.evaluation X.ringCatSheaf (op W)))
  let C : KernelFork (G.map d) :=
    KernelFork.ofι (G.map (kernel.ι d)) (by
      rw [← G.map_comp, kernel.condition, G.map_zero])
  let P : IsLimit C := isLimitOfHasKernelOfPreservesLimit G d
  let B := ModuleCat.kernelCone (G.map d)
  let Q : IsLimit B := ModuleCat.kernelIsLimit (G.map d)
  let E : C.pt ≅ B.pt := IsLimit.conePointUniqueUpToIso P Q
  have hc : E.hom ≫ B.ι = C.ι := Q.fac C WalkingParallelPair.zero
  have read (z : chartSections W (kernel d)) :
      B.ι.hom (E.hom.hom z) =
        ((kernel.ι d).val.app (op W)).hom z :=
    DFunLike.congr_fun (congrArg (fun m : C.pt ⟶ G.obj (nativeSameFFiniteStructureCechSheafCochains X 1) =>
      m.hom) hc) z
  have inject : Function.Injective E.hom.hom :=
    (ConcreteCategory.bijective_of_isIso (C := ModuleCat.{u} (X.ringCatSheaf.val.obj (op W))) E.hom).1
  have incInject : Function.Injective B.ι.hom :=
    (ModuleCat.mono_iff_injective B.ι).mp (Fork.IsLimit.mono Q)
  intro z z' h
  exact inject (incInject ((read z).trans (h.trans (read z').symm)))

#print axioms nativeSameFFiniteCechSheafBoundaryToOneKernel_ι
#print axioms nativeSameFFiniteCechSheafOneKernel_ι_app_injective
end HigherReconstruction.D5ActualAffine
end
