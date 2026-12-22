import HigherReconstruction.PeifferNodeActualCechKernelSetEquiv31
import HigherReconstruction.PeifferNodeActualCechKernelColumnsCarrierAction31

/-! Read a compatible chart-matrix action on the *original* scalar and
anti-fixed pair, via the same chosen plain kernel equivalence. This is a
transport of values, not a proof of linearity or endomorphism-ring comparison. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Cech
universe u

variable (k : Type u) [Field k] [NeZero (2 : k)]
attribute [local instance] literalNodeOriginalCompletionAlgebra31
  literalNodeOriginalConeUAlgebra31 literalNodeOriginalConeWAlgebra31

variable (m : Matrix (Fin 2) (Fin 2) (LiteralCompletedNodeU31 k))
  (n : Matrix (Fin 2) (Fin 2) (LiteralCompletedNodeW31 k))
  (hM : m.map (literalCompletedNodeResU31 k) * literalNodeCompletedMarkGauge31 k 1 =
    literalNodeCompletedMarkGauge31 k 1 * n.map (literalCompletedNodeResW31 k))

def literalCompletedNodeActualOriginalCoordinateAction31
    (p : Formal k × (reflection k).anti) : Formal k × (reflection k).anti :=
  let E := literalCompletedNodeActualRawKernelPairEquiv31 k
  let z : LiteralCompletedNodeCechZeroCarrier31 k 0 ×
      LiteralCompletedNodeCechZeroCarrier31 k 1 := E p
  E.symm (literalCompletedNodeCechApplyToKernelColumns31 k m n hM z)

/-- Exact recovery by the same (E), not a new choice of inverse. -/
theorem literalCompletedNodeActualOriginalCoordinateAction_kernel31
    (p : Formal k × (reflection k).anti) :
    let E := literalCompletedNodeActualRawKernelPairEquiv31 k
    let z : LiteralCompletedNodeCechZeroCarrier31 k 0 ×
        LiteralCompletedNodeCechZeroCarrier31 k 1 := E p
    E (literalCompletedNodeActualOriginalCoordinateAction31 k m n hM p) =
      literalCompletedNodeCechApplyToKernelColumns31 k m n hM z :=
  (literalCompletedNodeActualRawKernelPairEquiv31 k).apply_symm_apply _

/-- On original inputs, the two kernel-coordinate values are exactly
the original matrix rows, with the scalar and line outputs kept separate. -/
theorem literalCompletedNodeActualOriginalCoordinateAction_value31
    (p : Formal k × (reflection k).anti) :
    let E := literalCompletedNodeActualRawKernelPairEquiv31 k
    let z : LiteralCompletedNodeCechZeroCarrier31 k 0 ×
        LiteralCompletedNodeCechZeroCarrier31 k 1 := E p
    let u := literalNodeMarkedMatrixApply31 m (z.1.val.1,z.2.val.1)
    let w := literalNodeMarkedMatrixApply31 n (z.1.val.2,z.2.val.2)
    let q := E (literalCompletedNodeActualOriginalCoordinateAction31 k m n hM p)
    (q.1.val,q.2.val) = ((u.1,w.1),(u.2,w.2)) := by
  let E := literalCompletedNodeActualRawKernelPairEquiv31 k
  let z : LiteralCompletedNodeCechZeroCarrier31 k 0 ×
      LiteralCompletedNodeCechZeroCarrier31 k 1 := E p
  have he : E (literalCompletedNodeActualOriginalCoordinateAction31 k m n hM p) =
      literalCompletedNodeCechApplyToKernelColumns31 k m n hM z :=
    literalCompletedNodeActualOriginalCoordinateAction_kernel31 k m n hM p
  have hr := congrArg (fun v : LiteralCompletedNodeCechZeroCarrier31 k 0 ×
      LiteralCompletedNodeCechZeroCarrier31 k 1 => (v.1.val,v.2.val)) he
  exact hr.trans (literalCompletedNodeCechApplyToKernelColumns_val31 k m n hM z)

#print axioms literalCompletedNodeActualOriginalCoordinateAction_kernel31
#print axioms literalCompletedNodeActualOriginalCoordinateAction_value31
end HigherReconstruction.ResidueDual.Node.Cech
end
