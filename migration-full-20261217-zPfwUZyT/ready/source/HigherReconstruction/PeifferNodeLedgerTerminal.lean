import HigherReconstruction.PeifferNodeLedgerGround
import HigherReconstruction.PeifferNodeGeometry

/-! # The sign-node recognition theorem with actual line support, point graph cut and residual calculations -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
universe u v
attribute [local instance] fixed_local
variable (k : Type u) [Field k] [CharZero k]
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 230000

theorem by_ledger : Ground.UsesLedger.{u,v} (ground k) :=
  Ground.usesLedger (ground k) (presentation k) (right_bound k) (sign_ready k)

#print axioms by_ledger
end HigherReconstruction.ResidueDual.Node

