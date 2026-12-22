import HigherReconstruction.PeifferNodeCompletedLiteralOverlap31
import HigherReconstruction.PeifferNodeCompletedBlowupFrame31
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-! The completed chart rings with their two actual localization maps
give exactly the frozen node Čech differential, with the same O(j) frame. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Cech
open TensorProduct
universe u
variable (k : Type u) [Field k]

local instance : Algebra (cone k) (Formal k) :=
  (baseEval (reflection k) (formalS k)).toRingHom.toAlgebra
local instance : Algebra (cone k) (chartU k) :=
  (Subalgebra.inclusion (show cone k ≤ chartU k from inf_le_left)).toRingHom.toAlgebra
local instance : Algebra (cone k) (chartW k) :=
  (Subalgebra.inclusion (show cone k ≤ chartW k from inf_le_right)).toRingHom.toAlgebra

def literalNodeChartPair31 : Pair k 0 ≃ₗ[cone k] (chartU k : Type u) × (chartW k : Type u) where
  toFun x := (⟨x.1.val,x.1.property⟩,⟨x.2.val,x.2.property⟩)
  invFun x := (⟨x.1.val,x.1.property⟩,⟨x.2.val,x.2.property⟩)
  left_inv := by rintro ⟨⟨_,_⟩,⟨_,_⟩⟩; rfl
  right_inv := by rintro ⟨⟨_,_⟩,⟨_,_⟩⟩; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def literalCompletedNodePairToCharts31 :
    (Formal k) ⊗[cone k] (Pair k 0) ≃ₗ[Formal k]
      (LiteralCompletedNodeU31 k × LiteralCompletedNodeW31 k) :=
  (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl (Formal k) (Formal k))
    (literalNodeChartPair31 k)).trans
      (TensorProduct.prodRight (cone k) (Formal k) (Formal k) (chartU k) (chartW k))

theorem literalCompletedNodePairToCharts_tmul31 (a : Formal k) (z : Pair k 0) :
    literalCompletedNodePairToCharts31 k (a ⊗ₜ[cone k] z) =
      ((a ⊗ₜ[cone k] (literalNodeChartPair31 k z).1),
       (a ⊗ₜ[cone k] (literalNodeChartPair31 k z).2)) := by
  simp only [literalCompletedNodePairToCharts31, LinearEquiv.trans_apply,
    TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply, TensorProduct.prodRight_tmul]

def literalCompletedNodeChartDiff31 (j : ℤ) :
    (LiteralCompletedNodeU31 k × LiteralCompletedNodeW31 k) →ₗ[Formal k]
      LiteralCompletedNodeOverlap31 k :=
  (literalCompletedNodeResU31 k).toLinearMap.comp
    (LinearMap.fst (Formal k) (LiteralCompletedNodeU31 k) (LiteralCompletedNodeW31 k)) -
  (LinearMap.mulLeft (Formal k) ((1 : Formal k) ⊗ₜ[cone k] literalNodeRatioShift31 k j)).comp
    ((literalCompletedNodeResW31 k).toLinearMap.comp
      (LinearMap.snd (Formal k) (LiteralCompletedNodeU31 k) (LiteralCompletedNodeW31 k)))

theorem literalCompletedNodeChartDiff_apply31 (j : ℤ)
    (z : LiteralCompletedNodeU31 k × LiteralCompletedNodeW31 k) :
    literalCompletedNodeChartDiff31 k j z =
      literalCompletedNodeResU31 k z.1 - ((1 : Formal k) ⊗ₜ[cone k] literalNodeRatioShift31 k j) *
        literalCompletedNodeResW31 k z.2 := rfl

theorem literalCompletedNodeChartCechCoordinates31 (j : ℤ) :
    (literalCompletedNodeChartDiff31 k j).comp (literalCompletedNodePairToCharts31 k).toLinearMap =
      (literalNodeFramedDelta31 k j).baseChange (Formal k) := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro a z
  change literalCompletedNodeChartDiff31 k j (literalCompletedNodePairToCharts31 k
    (a ⊗ₜ[cone k] z)) = (literalNodeFramedDelta31 k j).baseChange (Formal k) (a ⊗ₜ[cone k] z)
  rw [literalCompletedNodePairToCharts_tmul31, literalCompletedNodeChartDiff_apply31,
    literalCompletedNodeResU_tmul31, literalCompletedNodeResW_tmul31, LinearMap.baseChange_tmul,
    literalNodeFramedDelta_apply31]
  change (a ⊗ₜ[cone k] z.1.val) -
    ((1 : Formal k) ⊗ₜ[cone k] literalNodeRatioShift31 k j) * (a ⊗ₜ[cone k] z.2.val) =
      a ⊗ₜ[cone k] (z.1.val - literalNodeRatioShift31 k j * z.2.val)
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, TensorProduct.tmul_sub]

theorem literalCompletedNodeChartCechSame31 (j : ℤ) :
    (literalCompletedNodeChartDiff31 k j).comp (literalCompletedNodePairToCharts31 k).toLinearMap =
      ((delta k j).baseChange (Formal k)).comp
        ((literalNodeChartFrames31 k j).toLinearMap.baseChange (Formal k)) :=
  (literalCompletedNodeChartCechCoordinates31 k j).trans (literalCompletedNodeFrame_delta31 k j).symm

theorem literalCompletedNodeChartDiff_onto31 (j : ℤ) (hj : -1 ≤ j) :
    Function.Surjective (literalCompletedNodeChartDiff31 k j) := by
  have h : Function.Surjective (literalNodeFramedDelta31 k j) :=
    (onto k j hj).comp (literalNodeChartFrames31 k j).surjective
  have gh : Function.Surjective ((literalNodeFramedDelta31 k j).baseChange (Formal k)) :=
    LinearMap.lTensor_surjective (Formal k) h
  intro a
  obtain ⟨v,hv⟩ := gh a
  refine ⟨literalCompletedNodePairToCharts31 k v, ?_⟩
  exact (DFunLike.congr_fun (literalCompletedNodeChartCechCoordinates31 k j) v).trans hv

#print axioms literalCompletedNodePairToCharts_tmul31
#print axioms literalCompletedNodeChartDiff_apply31
#print axioms literalCompletedNodeChartCechCoordinates31
#print axioms literalCompletedNodeChartCechSame31
#print axioms literalCompletedNodeChartDiff_onto31
end HigherReconstruction.ResidueDual.Node.Cech
end
