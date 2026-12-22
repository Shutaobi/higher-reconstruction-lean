import HigherReconstruction.PeifferNodePointGround
import HigherReconstruction.PeifferNodeGeometry

/-! # The sign-node recognition theorem with actual point and residual calculations -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
universe u
attribute [local instance] fixed_local
variable (k : Type u) [Field k] [CharZero k]
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 230000

theorem by_point : Ground.UsesPoint (ground k) :=
  Ground.usesPoint (ground k) (presentation k) (right_bound k) (sign_ready k)

#print axioms by_point
end HigherReconstruction.ResidueDual.Node

