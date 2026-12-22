import HigherReconstruction.HR67SameFOriginalPushedCechResolutionHOne
import HigherReconstruction.HR67SameFFiniteCechBaseHOnePresheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-! Compare the actual degree-one kernel of the same pushed Čech sheaf
complex with its actual base presheaf kernel. The comparison preserves
the degree-zero boundary, not just the underlying kernel object.
No cohomology theorem or derived direct image is used. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u

private abbrev originalPushedCechForget (R : CommRingCat.{u}) :
    (Spec R).Modules ⥤ PresheafOfModules.{u} (Spec R).ringCatSheaf.val :=
  SheafOfModules.forget.{u} (Spec R).ringCatSheaf

variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}}

def nativeSameFOriginalPushedCechCyclesForgetIso (f : X ⟶ Spec R) :
    (originalPushedCechForget R).obj (kernel (nativeSameFOriginalPushedCechShort f).g) ≅
      nativeSameFFiniteCechBaseCocyclePresheaf f := by
  let U := originalPushedCechForget R
  let S := nativeSameFOriginalPushedCechShort f
  change U.obj (kernel S.g) ≅ kernel (U.map S.g)
  exact PreservesKernel.iso U S.g

theorem nativeSameFOriginalPushedCechCyclesForgetIso_hom_ι (f : X ⟶ Spec R) :
    (nativeSameFOriginalPushedCechCyclesForgetIso f).hom ≫
        kernel.ι (nativeSameFFiniteCechBasePushedPresheafDifferential f 1) =
      (originalPushedCechForget R).map (kernel.ι (nativeSameFOriginalPushedCechShort f).g) := by
  let U := originalPushedCechForget R
  let S := nativeSameFOriginalPushedCechShort f
  let e := nativeSameFOriginalPushedCechCyclesForgetIso f
  change e.hom ≫ kernel.ι (U.map S.g) = U.map (kernel.ι S.g)
  have hInv : e.inv ≫ U.map (kernel.ι S.g) = kernel.ι (U.map S.g) :=
    PreservesKernel.iso_inv_ι U S.g
  calc
    _ = e.hom ≫ (e.inv ≫ U.map (kernel.ι S.g)) :=
      congrArg (fun g : kernel (U.map S.g) ⟶ U.obj S.X₂ => e.hom ≫ g) hInv.symm
    _ = _ := e.hom_inv_id_assoc _

theorem nativeSameFOriginalPushedCechCyclesForgetIso_boundary (f : X ⟶ Spec R) :
    let S := nativeSameFOriginalPushedCechShort f
    (originalPushedCechForget R).map (kernel.lift S.g S.f S.zero) ≫
        (nativeSameFOriginalPushedCechCyclesForgetIso f).hom =
      nativeSameFFiniteCechBaseBoundaryToCycles f := by
  let U := originalPushedCechForget R
  let S := nativeSameFOriginalPushedCechShort f
  let b := kernel.lift S.g S.f S.zero
  let e := nativeSameFOriginalPushedCechCyclesForgetIso f
  let j := kernel.ι (U.map S.g)
  let c : U.obj S.X₁ ⟶ kernel (U.map S.g) := nativeSameFFiniteCechBaseBoundaryToCycles f
  change U.map b ≫ e.hom = c
  have he : e.hom ≫ j = U.map (kernel.ι S.g) :=
    nativeSameFOriginalPushedCechCyclesForgetIso_hom_ι f
  have hb : b ≫ kernel.ι S.g = S.f := kernel.lift_ι _ _ _
  have hc : c ≫ j = U.map S.f := kernel.lift_ι _ _ _
  apply (cancel_mono j).mp
  calc
    _ = U.map b ≫ (e.hom ≫ j) := Category.assoc _ _ _
    _ = U.map b ≫ U.map (kernel.ι S.g) := congrArg (fun z => U.map b ≫ z) he
    _ = U.map (b ≫ kernel.ι S.g) := (U.map_comp b (kernel.ι S.g)).symm
    _ = U.map S.f := congrArg (fun z : S.X₁ ⟶ S.X₂ => U.map z) hb
    _ = _ := hc.symm

#print axioms nativeSameFOriginalPushedCechCyclesForgetIso_hom_ι
#print axioms nativeSameFOriginalPushedCechCyclesForgetIso_boundary
end HigherReconstruction.D5ActualAffine
end
