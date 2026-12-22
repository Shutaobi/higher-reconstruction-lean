import HigherReconstruction.HFNegative
import HigherReconstruction.GUFamily

/-!
# The arbitrary non-lifting ideal exists already on the actual D₅ threefold
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
open Edge Disk GenericDoubleRoot Singular Affine
open scoped TensorProduct
attribute [local instance] Disk.Ordered.scalars
universe u
variable {K : Type u} [Field K] {c : K}
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 3000000
open FiniteQuotient FiniteQuotient.Standard Cech BalancedModel

namespace GeometryMap
variable [CharZero K] {M : Type u} [AddCommGroup M] [Module (Local.BaseRing c) M]
    [Module K M] [IsScalarTower K (Local.BaseRing c) M]

set_option maxRecDepth 8000
set_option maxHeartbeats 5500000


open FiniteQuotient.Recognition.Periodic
attribute [local instance] local_ring noeth

namespace Reduction

open HigherReconstruction.D5Contact.Formal.Geometry.Fibre.FibreLift
open HigherReconstruction.D5Contact.Formal.Geometry.Fibre.FibreLift.TestIdeal

/-- Same base, different module: endomorphism depth and t-regularity
alone do not permit the specialization argument. -/
theorem test_ideal (c : K) :
    let J := I (Local.time c) (Local.dy c)
    Time.Regular (Local.time c) J ∧
      Depth.Weak (Module.End (Local.BaseRing c) J) [Local.dz c,Local.dy c,Local.time c] ∧
      ¬ Function.Surjective (fun f : Module.End (Local.BaseRing c) J => Time.cut (Local.time c) f) := by
  have ht := Local.in_maximal c (Local.time c) (by simp)
  have hx := Local.in_maximal c (Local.dy c) (by simp)
  have hy := Local.in_maximal c (Local.dz c) (by simp)
  exact counter (time_first hx hy (Local.depth_three c)) ht hx

#print axioms test_ideal

end Reduction

end GeometryMap
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

