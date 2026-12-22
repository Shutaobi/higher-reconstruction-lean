import HigherReconstruction.DiagonalBRTVLiteralFixedDegreeSlotTensor21
import HigherReconstruction.DiagonalBRTVLiteralFixedDegreeScalarDifferential21
import Mathlib.RingTheory.TensorProduct.Basic

/-! The existing finite slot tensor equivalence is the scalar-extension
map on pure tensors for the existing literal coefficient-entry map.
This joins the two actual fixed-grade reads, without using flatness. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open scoped TensorProduct
universe u v
variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]

open scoped Classical in
private theorem literalSlotBasisCoordinate21 (S T : Shape) (R : Type*) [CommRing R] (n : ℤ)
    (i j : LiteralAllowedEntry21 S T n) :
    literalSlotCoordinateEquiv21 S T R n (literalSlotBasis21 S T R n i) j =
      if j = i then 1 else 0 := by
  letI : Fintype (LiteralAllowedEntry21 S T n) := Fintype.ofFinite _
  rw [literalSlotBasis21,Module.Basis.map_apply,LinearEquiv.apply_symm_apply,Pi.basisFun_apply]
  by_cases h : j = i <;> simp [Pi.single_apply,h]

theorem literalEntryCoeffSlot_basis21 (S T : Shape) (n : ℤ) (i : LiteralAllowedEntry21 S T n) :
    literalEntryCoeffSlot21 (algebraMap A B) S T n (literalSlotBasis21 S T A n i) =
      literalSlotBasis21 S T B n i := by
  classical
  apply (literalSlotCoordinateEquiv21 S T B n).injective
  funext j
  change algebraMap A B (literalSlotCoordinateEquiv21 S T A n (literalSlotBasis21 S T A n i) j) =
    literalSlotCoordinateEquiv21 S T B n (literalSlotBasis21 S T B n i) j
  simp only [literalSlotBasisCoordinate21]
  by_cases h : j = i <;> simp [h]

private def literalSlotTensorCoeffLift21 (S T : Shape) (n : ℤ) :
    B ⊗[A] S.entries T A n →ₗ[B] S.entries T B n := by
  letI : Module A (S.entries T B n) := Module.compHom _ (algebraMap A B)
  letI : IsScalarTower A B (S.entries T B n) :=
    IsScalarTower.of_compHom (R:=A) (A:=B) (M:=S.entries T B n)
  let f := literalEntryCoeffSlot21 (algebraMap A B) S T n
  let h : S.entries T A n →ₗ[A] S.entries T B n :=
    { toFun := f
      map_add' := fun x y => f.map_add x y
      map_smul' := fun a x => f.map_smulₛₗ a x }
  exact h.liftBaseChange B

private theorem literalSlotTensorCoeffLift_tmul21 (S T : Shape) (n : ℤ)
    (b : B) (x : S.entries T A n) :
    literalSlotTensorCoeffLift21 (A:=A) (B:=B) S T n (b ⊗ₜ[A] x) =
      b • literalEntryCoeffSlot21 (algebraMap A B) S T n x := by
  simp only [literalSlotTensorCoeffLift21, LinearMap.liftBaseChange_tmul]

theorem literalSlotTensorEquiv_tmul21 (S T : Shape) (n : ℤ)
    (b : B) (x : S.entries T A n) :
    literalSlotTensorEquiv21 (A:=A) (B:=B) S T n (b ⊗ₜ[A] x) =
      b • literalEntryCoeffSlot21 (algebraMap A B) S T n x := by
  let p := (literalSlotBasis21 S T A n).baseChange B
  have he : (literalSlotTensorEquiv21 (A:=A) (B:=B) S T n).toLinearMap =
      literalSlotTensorCoeffLift21 S T n := by
    apply p.ext
    intro i
    change literalSlotTensorEquiv21 (A:=A) (B:=B) S T n (p i) =
      literalSlotTensorCoeffLift21 (A:=A) (B:=B) S T n (p i)
    rw [show p i = (1 : B) ⊗ₜ[A] (literalSlotBasis21 S T A n i) from
        Module.Basis.baseChange_apply _ _ _,
      literalSlotTensorEquiv_basis21,literalSlotTensorCoeffLift_tmul21,one_smul,
      literalEntryCoeffSlot_basis21]
  exact (DFunLike.congr_fun he (b ⊗ₜ[A] x)).trans (literalSlotTensorCoeffLift_tmul21 S T n b x)

#print axioms literalEntryCoeffSlot_basis21
#print axioms literalSlotTensorEquiv_tmul21

end HigherReconstruction.PointRecovery.Morita.Z2
end
