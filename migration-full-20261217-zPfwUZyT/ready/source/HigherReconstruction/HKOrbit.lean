import HigherReconstruction.HKAction
import HigherReconstruction.HDShift

/-!
# Discharge Orbit on the completed D₅ surface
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

open Chart IsLocalRing
open Fibre.McKay
attribute [local instance] central_local
variable {A : V → Type u} [∀ i, AddCommGroup (A i)] [∀ i, Module (centralRing K) (A i)]

theorem McKayClass.orbit (a : McKayClass K A) : Orbit K A := by
  obtain ⟨σ,_,_,C,d⟩ := surface_action a
  exact ⟨fun i => (C i).B,fun i => Fin (C i).n → centralRing K,
    inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    σ,fun i => ⟨(C i).p⟩,d⟩

#print axioms McKayClass.orbit

end Reduction

end GeometryMap
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

