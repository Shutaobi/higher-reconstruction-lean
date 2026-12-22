import HigherReconstruction.PeifferNodeSkewBound
import HigherReconstruction.PeifferNodeActualBound
import HigherReconstruction.PeifferNodeSurface

/-! # Eliminating the ordinary gldim premise for the actual completed node
Local algebra, the odd pairing on the node, and the right/global bounds
are all proved. The remaining inputs are named separately by DgWitness,
Geometric and Ground.UsesComparison. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
universe u v w₁ w₂ w₃ w₄ w₅
variable (k : Type u) [Field k] [NeZero (2:k)]
set_option maxHeartbeats 1100000

theorem right_bound : (ground k).DimBound := node_third k

theorem both_bounds : (ground k).Bounds :=
  (ground k).bounds (right_bound k)

theorem by_comparison :
    Ground.UsesComparison.{u,v,w₁,w₂,w₃,w₄,w₅} (ground k) (right_bound k) :=
  Ground.usesComparison (ground k) (right_bound k)

#print axioms right_bound
#print axioms both_bounds
#print axioms by_comparison
end HigherReconstruction.ResidueDual.Node

