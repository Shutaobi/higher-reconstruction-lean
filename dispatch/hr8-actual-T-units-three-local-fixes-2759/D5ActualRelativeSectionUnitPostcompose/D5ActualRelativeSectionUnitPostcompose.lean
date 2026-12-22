import D5ActualRelativeSectionUnit
import Mathlib.CategoryTheory.Whiskering

/-! Postcomposition of the actual semilinear section units. This
makes it possible to state the universal pullback property for the
same sheaf and its specified unit, without selecting another bundle. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X Y : Scheme.{u}} {g : Y ⟶ X} {T : X.Modules}

def nativeActualSectionsOnPreimagesMap (g : Y ⟶ X) {M N : Y.Modules} (f : M ⟶ N) :
    nativeActualSectionsOnPreimages g M ⟶ nativeActualSectionsOnPreimages g N :=
  Functor.whiskerLeft (TopologicalSpace.Opens.map g.base).op
    ((PresheafOfModules.toPresheaf _).map f.val)

namespace NativeActualRelativeSectionUnit
variable {M N P : Y.Modules}

theorem eq_of_nat {η ξ : NativeActualRelativeSectionUnit g T M} (h : η.nat = ξ.nat) : η = ξ := by
  cases η
  cases ξ
  cases h
  rfl

def postcompose (η : NativeActualRelativeSectionUnit g T M) (f : M ⟶ N) :
    NativeActualRelativeSectionUnit g T N where
  nat := η.nat ≫ nativeActualSectionsOnPreimagesMap g f
  smul_app W r x := by
    let V := g ⁻¹ᵁ W
    let a : Y.presheaf.obj (op V) := (g.app W).hom r
    let F : chartSections V M →ₗ[Y.presheaf.obj (op V)] chartSections V N := (f.val.app (op V)).hom
    let z : chartSections V M := η.nat.app (op W) x
    change F (η.nat.app (op W) (r • x)) = a • F z
    have hy : η.nat.app (op W) (r • x) = a • z := η.smul_app W r x
    rw [hy, map_smul]

theorem postcompose_id (η : NativeActualRelativeSectionUnit g T M) :
    η.postcompose (𝟙 M) = η := by
  apply eq_of_nat
  ext W x
  rfl

theorem postcompose_comp (η : NativeActualRelativeSectionUnit g T M) (f : M ⟶ N) (k : N ⟶ P) :
    η.postcompose (f ≫ k) = (η.postcompose f).postcompose k := by
  apply eq_of_nat
  ext W x
  rfl

#print axioms postcompose
#print axioms postcompose_id
#print axioms postcompose_comp
end NativeActualRelativeSectionUnit
end HigherReconstruction.D5ActualAffine
end
