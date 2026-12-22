import HigherReconstruction.PeifferNodeActualChartOriginalGlueRead31
import HigherReconstruction.PeifferNodeOriginalCechGeneratorKernelReads31
import HigherReconstruction.PeifferNodeCompletedOriginalMarkedMatrices31

/-! The exact kernel membership for the scalar and positive line, in
the vector order of the original marked matrices. This uses the already
chosen two kernel equivalences and does not construct a new section
model or assert an identification with scheme sections. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Cech
open TensorProduct
universe u

variable (k : Type u) [Field k]
attribute [local instance] literalNodeOriginalCompletionAlgebra31
  literalNodeOriginalConeUAlgebra31 literalNodeOriginalConeWAlgebra31

/-- Two local columns in the original (scalar, line) order agree
through the actual positive frame, without transposing the matrices. -/
def literalCompletedNodeCechColumnMatch31
    (x : LiteralCompletedNodeU31 k × LiteralCompletedNodeU31 k)
    (y : LiteralCompletedNodeW31 k × LiteralCompletedNodeW31 k) : Prop :=
  (literalCompletedNodeResU31 k x.1, literalCompletedNodeResU31 k x.2) =
    (literalCompletedNodeResW31 k y.1,
      literalNodeCompletedMarkFrame31 k 1 * literalCompletedNodeResW31 k y.2)

private theorem literalCompletedNodeCechScalarFrameOne31 :
    literalNodeCompletedMarkFrame31 k 0 = (1 : LiteralCompletedNodeOverlap31 k) :=
  (congrArg (fun z : Laurent k => (1 : Formal k) ⊗ₜ[cone k] z)
    (literalNodeRatioShift_zero31 k)).trans (Algebra.TensorProduct.one_def).symm

/-- Exact membership equivalence, not just an identity on the three
generators: split the actual matched columns into the two checked
literal difference kernels and conversely. -/
theorem literalCompletedNodeCechColumnMatch_iff_kernels31
    (z0 z1 : LiteralCompletedNodeU31 k × LiteralCompletedNodeW31 k) :
    literalCompletedNodeCechColumnMatch31 k (z0.1,z1.1) (z0.2,z1.2) ↔
      literalCompletedNodeChartDifferenceLinear31 k 0 z0 = 0 ∧
        literalCompletedNodeChartDifferenceLinear31 k 1 z1 = 0 := by
  have h0 : literalCompletedNodeChartDifferenceLinear31 k 0 z0 = 0 ↔
      literalCompletedNodeResU31 k z0.1 = literalCompletedNodeResW31 k z0.2 := by
    have h := literalCompletedNodeChartOverlapIff31 k 0 z0
    change literalCompletedNodeChartDifferenceLinear31 k 0 z0 = 0 ↔
      literalCompletedNodeResU31 k z0.1 =
        literalNodeCompletedMarkFrame31 k 0 * literalCompletedNodeResW31 k z0.2 at h
    simpa only [literalCompletedNodeCechScalarFrameOne31 k, one_mul] using h
  have h1 : literalCompletedNodeChartDifferenceLinear31 k 1 z1 = 0 ↔
      literalCompletedNodeResU31 k z1.1 =
        literalNodeCompletedMarkFrame31 k 1 * literalCompletedNodeResW31 k z1.2 :=
    literalCompletedNodeChartOverlapIff31 k 1 z1
  constructor
  · intro h
    change (literalCompletedNodeResU31 k z0.1, literalCompletedNodeResU31 k z1.1) =
      (literalCompletedNodeResW31 k z0.2,
        literalNodeCompletedMarkFrame31 k 1 * literalCompletedNodeResW31 k z1.2) at h
    exact ⟨h0.mpr (congrArg Prod.fst h), h1.mpr (congrArg Prod.snd h)⟩
  · rintro ⟨p,q⟩
    exact Prod.ext (h0.mp p) (h1.mp q)

variable [NeZero (2 : k)]

/-- Arbitrary original R⊕M input in the literal column equalizer.
Both values are the previous single choices, with their own exact
kernel membership witnesses. -/
def literalCompletedNodeCechChosenKernelColumnsMatch31
    (s : Formal k) (m : (reflection k).anti) :=
  let c0 := literalCompletedNodeActualFixedReadEquiv31 k s
  let c1 := literalCompletedNodeActualLineReadEquiv31 k m
  (literalCompletedNodeCechColumnMatch_iff_kernels31 k c0.val c1.val).2
    ⟨c0.property,c1.property⟩

#print axioms literalCompletedNodeCechColumnMatch_iff_kernels31
#print axioms literalCompletedNodeCechChosenKernelColumnsMatch31
end HigherReconstruction.ResidueDual.Node.Cech
end
