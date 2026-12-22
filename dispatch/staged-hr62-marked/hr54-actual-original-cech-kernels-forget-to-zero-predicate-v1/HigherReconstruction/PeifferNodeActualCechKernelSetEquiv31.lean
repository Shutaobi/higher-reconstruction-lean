import HigherReconstruction.PeifferNodeOriginalCechGeneratorKernelReads31

/-! Forget the already declared scalar and line linear-equivalence
structures of the original charts. The targets here are just the two
actual zero predicates. In particular no Module or Semiring structure on
a concrete kernel carrier is asked for again. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Cech
universe u

variable (k : Type u) [Field k] [NeZero (2 : k)]
attribute [local instance] literalNodeOriginalCompletionAlgebra31
  literalNodeOriginalConeUAlgebra31 literalNodeOriginalConeWAlgebra31

def literalCompletedNodeActualFixedRawEquiv31 :
    Formal k ≃ {z : LiteralCompletedNodeU31 k × LiteralCompletedNodeW31 k //
      literalCompletedNodeChartDifferenceLinear31 k 0 z = 0} :=
  (literalCompletedNodeActualFixedReadEquiv31 k).toEquiv

def literalCompletedNodeActualLineRawEquiv31 :
    (reflection k).anti ≃ {z : LiteralCompletedNodeU31 k × LiteralCompletedNodeW31 k //
      literalCompletedNodeChartDifferenceLinear31 k 1 z = 0} :=
  (literalCompletedNodeActualLineReadEquiv31 k).toEquiv

/-- Both components are on the same original two charts, using their
already selected inverse functions. This is only an equivalence of carriers. -/
def literalCompletedNodeActualRawKernelPairEquiv31 :=
  Equiv.prodCongr (literalCompletedNodeActualFixedRawEquiv31 k)
    (literalCompletedNodeActualLineRawEquiv31 k)

theorem literalCompletedNodeActualRawKernelPairEquiv_read31
    (p : Formal k × (reflection k).anti) :
    let z := literalCompletedNodeActualRawKernelPairEquiv31 k p
    (z.1.val,z.2.val) =
      ((literalCompletedNodeActualFixedReadEquiv31 k p.1).val,
        (literalCompletedNodeActualLineReadEquiv31 k p.2).val) := rfl

#print axioms literalCompletedNodeActualFixedRawEquiv31
#print axioms literalCompletedNodeActualLineRawEquiv31
#print axioms literalCompletedNodeActualRawKernelPairEquiv_read31
end HigherReconstruction.ResidueDual.Node.Cech
end
