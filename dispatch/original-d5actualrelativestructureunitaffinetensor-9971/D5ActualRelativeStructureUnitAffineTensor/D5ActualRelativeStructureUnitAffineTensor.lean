import D5ActualRelativeStructureUnitCanonical
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! The ordinary scalar summand has the exact tensor read for the
canonical structure-sheaf unit, on the actual preimage of an open.
No flatness, affine model replacement, or base-change premise is used. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct
universe u
variable {X Y : Scheme.{u}}

theorem nativeActualRelativeStructureUnit_isActualAffineBaseChange
    (g : Y ⟶ X) (W : X.Opens) :
    (nativeActualRelativeStructureUnit g).IsActualAffineBaseChange W := by
  let η := nativeActualRelativeStructureUnit g
  let R : CommRingCat.{u} := X.presheaf.obj (op W)
  let D : CommRingCat.{u} := nativeActualPullbackRing g W
  letI : Algebra R D := (g.app W).hom.toAlgebra
  letI : Module R (chartSections (g ⁻¹ᵁ W) (nativeStructureModule Y)) :=
    Module.compHom (chartSections (g ⁻¹ᵁ W) (nativeStructureModule Y)) (g.app W).hom
  letI : IsScalarTower R D (chartSections (g ⁻¹ᵁ W) (nativeStructureModule Y)) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  change IsBaseChange D (η.sectionAt W)
  refine IsBaseChange.of_equiv (TensorProduct.AlgebraTensorModule.rid R D D) ?_
  intro x
  let x₀ : R := x
  have hunit : η.sectionAt W x = (g.app W).hom x₀ :=
    (η.sectionAt_apply W x).trans (nativeActualRelativeStructureUnit_app g W x₀)
  change TensorProduct.AlgebraTensorModule.rid R D D ((1 : D) ⊗ₜ[R] x₀) =
    η.sectionAt W x
  rw [TensorProduct.AlgebraTensorModule.rid_tmul, hunit]
  exact (Algebra.smul_def x₀ (1 : D)).trans (mul_one _)

#print axioms nativeActualRelativeStructureUnit_isActualAffineBaseChange
end HigherReconstruction.D5ActualAffine
end
