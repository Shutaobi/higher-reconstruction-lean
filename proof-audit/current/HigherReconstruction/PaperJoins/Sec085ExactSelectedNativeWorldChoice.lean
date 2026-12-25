import HigherReconstruction.PaperJoins.Sec085GenuineOldPeriodicDGCoordinateRead
import HigherReconstruction.PaperJoins.Sec085KellerSYActualPretriangulatedAndHZeroKaroubiTransport

/-! Choose the actual native display of the selected dg model, rather
than assume a coordinate read with all arrows. A model constructed as
the native world of its genuine small-Hom table has this witness by
rfl. The source's native pre-triangulation is transported along the
already verified same-object embedding. No statement about a general
abstract Perfect family or an unrelated dg enhancement is made. -/
noncomputable section
namespace HigherReconstruction.Periodic.Cat.DG
open HigherReconstruction.PointRecovery.Morita
open HigherReconstruction.PeifferBar.Adjoined
universe u v
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
variable {k : Type u} [Field k]
variable (X : World.{u,v} k)

structure NativeLiteralWorldChoice85 where
  labels : Type v
  raw : Table.{u,u,v} k labels
  same : X = HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.actualNativeTableOldWorld85 raw

namespace NativeLiteralWorldChoice85
variable {X}
variable (x : NativeLiteralWorldChoice85 X)

include x in
theorem read : GenuineOldPeriodicDGRead85 X.B := by
  rw [x.same]
  exact actualNativeOldWorldHasGenuinePeriodicRead85 x.raw

theorem pre (h : x.raw.Pretriangulated) : X.B.chain.table.Pretriangulated := by
  rw [x.same]
  exact actualSYOldWorldPretriangulatedFromOriginal85 x.raw h

#print axioms NativeLiteralWorldChoice85.read
#print axioms NativeLiteralWorldChoice85.pre
end NativeLiteralWorldChoice85
end HigherReconstruction.Periodic.Cat.DG
end
