import D5ActualOriginalSixArcOffDyNonzero
import D5ActualScalarInjectiveAfterFlat
import D5ActualTensorLeftMulScalar
import HROriginalKMActualOriginalCompletionFlat

/-! No completed domain assumption. First check dy on each literal
original arc chart and then transport injectivity through the actual
surface completion flatness. The displayed multiplier is the real
same completed contraction read of dy. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5ActualAffine
open GenericDoubleRoot Weyl Singular
open HROriginalKMSixArcPairPrincipal HROriginalKMOriginalArcChartCompletedRings
open HROriginalKMActualOriginalCompletionFlat
open scoped TensorProduct
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c i : K) (hi : i ^ 2 = -1) (a : Option (Fin 5))

theorem originalSixCompletedOffDy_mul_injective
    (hDomain : IsDomain (firstArcTensor c (originalSixSurfaceWhole K a))) :
    Function.Injective (fun x : secondCompletedArcTensor c (originalSixSurfaceWhole K a) i hi =>
      completedTargetToSecondArcTensor c (originalSixSurfaceWhole K a) i hi (Local.dy c) * x) := by
  let F := firstArcTensor c (originalSixSurfaceWhole K a)
  letI : IsDomain F := hDomain
  letI : Algebra (Surface c) F := chartAffineContractionAlgebra c (originalSixSurfaceWhole K a) i hi
  letI : Algebra (Surface c) (Local.BaseRing c) := completedOriginalTargetAlgebra c
  letI : Module.Flat (Surface c) (Local.BaseRing c) := actualOriginalSurfaceCompletionFlat c
  have hArcMul : Function.Injective (fun x : F =>
      affineTargetToFirstArc c (originalSixSurfaceWhole K a) i hi (offSectionDy c) * x) :=
    fun _ _ h => mul_left_cancel₀ (originalSixArcOffDy_ne_zero c i hi a) h
  have hArcScalar : Function.Injective (fun x : F => offSectionDy c • x) := by
    change Function.Injective (fun x : F => algebraMap (Surface c) F (offSectionDy c) * x)
    exact hArcMul
  have h := actualScalar_injective_after_flat_tensor (D := Surface c) (R := Local.BaseRing c)
    (A := F) (offSectionDy c) hArcScalar
  have read : algebraMap (Surface c) (Local.BaseRing c) (offSectionDy c) = Local.dy c :=
    morphism_offSectionDy c
  rw [read] at h
  intro x y e
  apply h
  change ((Local.dy c : Local.BaseRing c) ⊗ₜ[Surface c] (1 : F)) * x =
    ((Local.dy c : Local.BaseRing c) ⊗ₜ[Surface c] (1 : F)) * y at e
  rw [actualTensor_tmul_one_mul_eq_leftScalar, actualTensor_tmul_one_mul_eq_leftScalar] at e
  exact e

#print axioms originalSixCompletedOffDy_mul_injective
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
