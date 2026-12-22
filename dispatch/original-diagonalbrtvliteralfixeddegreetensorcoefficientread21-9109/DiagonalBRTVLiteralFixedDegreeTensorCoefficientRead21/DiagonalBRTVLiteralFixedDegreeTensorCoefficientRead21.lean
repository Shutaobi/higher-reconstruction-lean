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

theorem literalSlotTensorEquiv_tmul21 (S T : Shape) (n : ℤ)
    (b : B) (x : S.entries T A n) :
    literalSlotTensorEquiv21 (A:=A) (B:=B) S T n (b ⊗ₜ[A] x) =
      b • literalEntryCoeffSlot21 (algebraMap A B) S T n x := by
  classical
  letI : Fintype (LiteralAllowedEntry21 S T n) := Fintype.ofFinite _
  let p := literalSlotBasis21 S T A n
  let E := literalSlotTensorEquiv21 (A:=A) (B:=B) S T n
  let f := literalEntryCoeffSlot21 (algebraMap A B) S T n
  change E (b ⊗ₜ[A] x) = b • f x
  have hx : (∑ i, p.repr x i • p i) = x := p.sum_repr x
  have hmove (a : A) (v : S.entries T A n) :
      b ⊗ₜ[A] (a • v) =
        b • (algebraMap A B a • ((1 : B) ⊗ₜ[A] v)) := by
    have hb : (1 : B) ⊗ₜ[A] (a • v) = (algebraMap A B a) ⊗ₜ[A] v := by
      rw [← TensorProduct.smul_tmul,Algebra.smul_def,mul_one]
    calc
      _ = b • ((1 : B) ⊗ₜ[A] (a • v)) := TensorProduct.tmul_eq_smul_one_tmul _ _
      _ = b • (algebraMap A B a ⊗ₜ[A] v) := congrArg
        (fun t : B ⊗[A] S.entries T A n => b • t) hb
      _ = _ := congrArg (fun t : B ⊗[A] S.entries T A n => b • t)
        (TensorProduct.tmul_eq_smul_one_tmul _ _)
  calc
    E (b ⊗ₜ[A] x) = E (b ⊗ₜ[A] (∑ i, p.repr x i • p i)) :=
      congrArg (fun y : S.entries T A n => E (b ⊗ₜ[A] y)) hx.symm
    _ = ∑ i, E (b ⊗ₜ[A] (p.repr x i • p i)) := by
      rw [TensorProduct.tmul_sum,map_sum]
    _ = ∑ i, b • f (p.repr x i • p i) := by
      apply Finset.sum_congr rfl
      intro i _
      have hE : E ((1 : B) ⊗ₜ[A] p i) = literalSlotBasis21 S T B n i :=
        literalSlotTensorEquiv_basis21 S T n i
      have hf : f (p i) = literalSlotBasis21 S T B n i :=
        literalEntryCoeffSlot_basis21 S T n i
      rw [hmove, E.map_smul, E.map_smul, f.map_smulₛₗ, hE, hf]
    _ = b • f (∑ i, p.repr x i • p i) := by rw [map_sum,Finset.smul_sum]
    _ = b • f x := congrArg (fun y : S.entries T A n => b • f y) hx

#print axioms literalEntryCoeffSlot_basis21
#print axioms literalSlotTensorEquiv_tmul21

end HigherReconstruction.PointRecovery.Morita.Z2
end
