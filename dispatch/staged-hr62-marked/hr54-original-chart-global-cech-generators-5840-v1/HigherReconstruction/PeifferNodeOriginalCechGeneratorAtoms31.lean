import HigherReconstruction.PeifferNodeCompletedCechPairIso31
import HigherReconstruction.PeifferNodeFramedPolynomialGlueExact31

/-! The original scalar and two marked line generators, in the
original untwisted U/W chart coordinates before and after the
same completion. This does not presume scheme sections. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Cech
open TensorProduct
universe u
variable (k : Type u) [Field k]
attribute [local instance] literalNodeOriginalCompletionAlgebra31
  literalNodeOriginalConeUAlgebra31 literalNodeOriginalConeWAlgebra31

private theorem originalNodeGlueOnePair31 :
    literalNodeUntwistedChartPair31 k (literalNodeFramedGlue0_31 k 1) =
      ((1 : ↥(chartU k)), (1 : ↥(chartW k))) := by
  apply Prod.ext
  · apply Subtype.ext
    rfl
  · apply Subtype.ext
    change literalNodeRatioShift31 k 0 * (1 : Laurent k) = 1
    rw [literalNodeRatioShift_zero31, mul_one]

private theorem originalNodeGlueAPair31 :
    literalNodeUntwistedChartPair31 k (literalNodeFramedGlue1_31 k (lineA k)) =
      (1, literalNodeJInW31 k) := by
  apply Prod.ext
  · apply Subtype.ext
    rfl
  · apply Subtype.ext
    change J k * (1 : Laurent k) = J k
    exact mul_one (J k)

private theorem originalNodeGlueBPair31 :
    literalNodeUntwistedChartPair31 k (literalNodeFramedGlue1_31 k (lineB k)) =
      (literalNodeTInU31 k, 1) := by
  apply Prod.ext
  · apply Subtype.ext
    rfl
  · apply Subtype.ext
    change J k * T k = 1
    exact (mul_comm (J k) (T k)).trans (TJ k)

/-- Actual completed chart reading of the original scalar unit. -/
theorem literalCompletedNodeGlueOneChartAtom31 (a : Formal k) :
    literalCompletedNodeUntwistedChartPair31 k (a ⊗ₜ[cone k] literalNodeFramedGlue0_31 k 1) =
      (a ⊗ₜ[cone k] (1 : ↥(chartU k)), a ⊗ₜ[cone k] (1 : ↥(chartW k))) :=
  (literalCompletedNodeUntwistedChartPair_tmul31 k a (literalNodeFramedGlue0_31 k 1)).trans
    (congrArg (fun z : ↥(chartU k) × ↥(chartW k) => (a ⊗ₜ[cone k] z.1, a ⊗ₜ[cone k] z.2))
      (originalNodeGlueOnePair31 k))

/-- Actual completed restrictions of the printed generator a. -/
theorem literalCompletedNodeGlueAChartAtom31 (a : Formal k) :
    literalCompletedNodeUntwistedChartPair31 k (a ⊗ₜ[cone k] literalNodeFramedGlue1_31 k (lineA k)) =
      (a ⊗ₜ[cone k] (1 : ↥(chartU k)), a ⊗ₜ[cone k] literalNodeJInW31 k) :=
  (literalCompletedNodeUntwistedChartPair_tmul31 k a (literalNodeFramedGlue1_31 k (lineA k))).trans
    (congrArg (fun z : ↥(chartU k) × ↥(chartW k) => (a ⊗ₜ[cone k] z.1, a ⊗ₜ[cone k] z.2))
      (originalNodeGlueAPair31 k))

/-- Actual completed restrictions of the printed generator b. -/
theorem literalCompletedNodeGlueBChartAtom31 (a : Formal k) :
    literalCompletedNodeUntwistedChartPair31 k (a ⊗ₜ[cone k] literalNodeFramedGlue1_31 k (lineB k)) =
      (a ⊗ₜ[cone k] literalNodeTInU31 k, a ⊗ₜ[cone k] (1 : ↥(chartW k))) :=
  (literalCompletedNodeUntwistedChartPair_tmul31 k a (literalNodeFramedGlue1_31 k (lineB k))).trans
    (congrArg (fun z : ↥(chartU k) × ↥(chartW k) => (a ⊗ₜ[cone k] z.1, a ⊗ₜ[cone k] z.2))
      (originalNodeGlueBPair31 k))

#print axioms literalCompletedNodeGlueOneChartAtom31
#print axioms literalCompletedNodeGlueAChartAtom31
#print axioms literalCompletedNodeGlueBChartAtom31
end HigherReconstruction.ResidueDual.Node.Cech
end
