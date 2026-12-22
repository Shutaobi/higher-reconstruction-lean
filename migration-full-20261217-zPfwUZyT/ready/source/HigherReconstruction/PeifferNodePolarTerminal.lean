import HigherReconstruction.PeifferNodePolarGround
import HigherReconstruction.PeifferNodePointNode

/-! # Sign node theorem, exact target polar presentation -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
universe u
variable (k : Type u) [Field k] [CharZero k]

theorem by_polar : Ground.UsesPolar (ground k) := Ground.usesPolar _ (by_point k)

#print axioms by_polar
end HigherReconstruction.ResidueDual.Node

