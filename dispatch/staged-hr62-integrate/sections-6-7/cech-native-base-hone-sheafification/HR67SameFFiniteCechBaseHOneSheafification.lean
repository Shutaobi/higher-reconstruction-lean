import HigherReconstruction.HR67SameFFiniteCechBaseHOnePresheaf
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-! Ordinary module-sheafification on the original base of the actual
pushed degree-one Čech cohomology presheaf. Its canonical unit is on
the same abelian presheaf. This does not identify the sheaf with a
right derived functor, or imply any vanishing. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}}

attribute [local instance] Types.instFunLike Types.instConcreteCategory

def nativeSameFFiniteCechBaseCechHOneSheaf (f : X ⟶ Spec R) : (Spec R).Modules :=
  (PresheafOfModules.sheafification (R := (Spec R).ringCatSheaf)
    (𝟙 (Spec R).ringCatSheaf.val)).obj (nativeSameFFiniteCechBaseCechHOnePresheaf f)

theorem nativeSameFFiniteCechBaseCechHOneSheaf_underlying (f : X ⟶ Spec R) :
    (nativeSameFFiniteCechBaseCechHOneSheaf f).val.presheaf =
      CategoryTheory.sheafify (Opens.grothendieckTopology (Spec R))
        (nativeSameFFiniteCechBaseCechHOnePresheaf f).presheaf :=
  rfl

def nativeSameFFiniteCechBaseCechHOneToSheaf (f : X ⟶ Spec R) :
    (nativeSameFFiniteCechBaseCechHOnePresheaf f).presheaf ⟶
      (nativeSameFFiniteCechBaseCechHOneSheaf f).val.presheaf :=
  CategoryTheory.toSheafify (Opens.grothendieckTopology (Spec R))
    (nativeSameFFiniteCechBaseCechHOnePresheaf f).presheaf

#print axioms nativeSameFFiniteCechBaseCechHOneSheaf
#print axioms nativeSameFFiniteCechBaseCechHOneSheaf_underlying
#print axioms nativeSameFFiniteCechBaseCechHOneToSheaf
end HigherReconstruction.D5ActualAffine
end
