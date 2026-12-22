import HigherReconstruction.HR67SameFFiniteCechBaseCutCochainNaturality
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian

/-! The actual ordinary H¹ presheaf of the native pushed Čech rows.
The two maps are the existing pushed differentials before
sheafification. The definition uses the actual categorical kernel
and cokernel in presheaves of modules over the original base rings. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}}

abbrev nativeSameFFiniteCechBasePushedPresheaf (f : X ⟶ Spec R) (n : ℕ) :
    PresheafOfModules.{u} (Spec R).ringCatSheaf.val :=
  ((nativeSameFActualModuleDirectImageFunctor f).obj
    (nativeSameFFiniteStructureCechSheafCochains X n)).val

abbrev nativeSameFFiniteCechBasePushedPresheafDifferential (f : X ⟶ Spec R) (n : ℕ) :
    nativeSameFFiniteCechBasePushedPresheaf f n ⟶
      nativeSameFFiniteCechBasePushedPresheaf f (n + 1) :=
  ((nativeSameFActualModuleDirectImageFunctor f).map
    (nativeSameFFiniteStructureCechSheafDifferential X n)).val

theorem nativeSameFFiniteCechBasePushedPresheafDifferential_square
    (f : X ⟶ Spec R) (n : ℕ) :
    nativeSameFFiniteCechBasePushedPresheafDifferential f n ≫
      nativeSameFFiniteCechBasePushedPresheafDifferential f (n + 1) = 0 := by
  apply PresheafOfModules.hom_ext
  intro W
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact DFunLike.congr_fun (nativeSameFFiniteCechBasePushedDelta_square f W.unop n) x

abbrev nativeSameFFiniteCechBaseCocyclePresheaf (f : X ⟶ Spec R) :
    PresheafOfModules.{u} (Spec R).ringCatSheaf.val :=
  kernel (nativeSameFFiniteCechBasePushedPresheafDifferential f 1)

def nativeSameFFiniteCechBaseBoundaryToCycles (f : X ⟶ Spec R) :
    nativeSameFFiniteCechBasePushedPresheaf f 0 ⟶ nativeSameFFiniteCechBaseCocyclePresheaf f :=
  kernel.lift (nativeSameFFiniteCechBasePushedPresheafDifferential f 1)
    (nativeSameFFiniteCechBasePushedPresheafDifferential f 0)
    (nativeSameFFiniteCechBasePushedPresheafDifferential_square f 0)

def nativeSameFFiniteCechBaseCechHOnePresheaf (f : X ⟶ Spec R) :
    PresheafOfModules.{u} (Spec R).ringCatSheaf.val :=
  cokernel (nativeSameFFiniteCechBaseBoundaryToCycles f)

def nativeSameFFiniteCechBaseCechHOneClass (f : X ⟶ Spec R) :
    nativeSameFFiniteCechBaseCocyclePresheaf f ⟶ nativeSameFFiniteCechBaseCechHOnePresheaf f :=
  cokernel.π (nativeSameFFiniteCechBaseBoundaryToCycles f)

theorem nativeSameFFiniteCechBaseBoundary_class_zero (f : X ⟶ Spec R) :
    nativeSameFFiniteCechBaseBoundaryToCycles f ≫ nativeSameFFiniteCechBaseCechHOneClass f = 0 :=
  cokernel.condition _

#print axioms nativeSameFFiniteCechBasePushedPresheafDifferential_square
#print axioms nativeSameFFiniteCechBaseCechHOnePresheaf
#print axioms nativeSameFFiniteCechBaseBoundary_class_zero
end HigherReconstruction.D5ActualAffine
end
