import HigherReconstruction.DiagonalBRTVLiteralFixedDegreeTensorCoefficientRead21
import HigherReconstruction.DiagonalBRTVLiteralMatrixSlotDifferential21

/-! At one integer degree the original signed slot differential commutes
with the original finite-slot tensor equivalence. No use of flatness,
completion, or of a scalar action on the categorical route. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open scoped TensorProduct
universe u v w z
variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
  {k : Type w} {K : Type z} [Field k] [Field K] {F : A}

theorem literalMatrixSlotTensorDifferential_comm21 (φ : k →+* A) (ψ : K →+* B)
    (Q T : Label F) (n : ℤ) :
    (literalSlotTensorEquiv21 (A:=A) (B:=B) Q.down.size T.down.size (n+1)).toLinearMap.comp
      ((literalMatrixSlotDifferential21 Q T n).baseChange B) =
    (literalMatrixSlotDifferential21 (literalEntryCoeffLabel21 (algebraMap A B) Q)
      (literalEntryCoeffLabel21 (algebraMap A B) T) n).comp
      (literalSlotTensorEquiv21 (A:=A) (B:=B) Q.down.size T.down.size n).toLinearMap := by
  apply LinearMap.ext
  intro t
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul b x =>
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.baseChange_tmul,
        literalSlotTensorEquiv_tmul21, map_smul]
      rw [literalMatrixSlotDifferential_coefficient21 φ (algebraMap A B) ψ Q T n x]
  | add t u h₁ h₂ => rw [map_add,map_add,h₁,h₂]

#print axioms literalMatrixSlotTensorDifferential_comm21

end HigherReconstruction.PointRecovery.Morita.Z2
end
