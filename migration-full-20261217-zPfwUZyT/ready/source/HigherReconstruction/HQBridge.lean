import HigherReconstruction.HOEndpoint
import HigherReconstruction.HQPin
import HigherReconstruction.D5GeoMarkedExhibit

/-!
# The literal marked shift determines the pinned exhibit for every dg zigzag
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

open HigherReconstruction.D5Contact.Formal.Geometry.Fibre
open HigherReconstruction.D5Contact.Formal.Geometry.Fibre.FibreLift
attribute [local instance] MF.scalars
variable {s : Symbols (Stable (Local.BaseRing c) M)}
    {φ : Stable (Local.BaseRing c) M ≃ₐ[K] Disk.Quot c}
    {P : Type u} [Ring P] [Algebra K P] {D : Diagram (0 : Weyl.Vec K) P}

variable [Module (S K) M] [IsScalarTower (S K) (Local.BaseRing c) M]
open Chart

variable {A : V → Type u} [∀ i, AddCommGroup (A i)] [∀ i, Module (centralRing K) (A i)]

open Fibre.McKay

open Odd
attribute [local instance] Disk.tower Transfer.disk_finite Disk.fibre
namespace MarkedComparison
variable (b : MarkedComparison s A D)

open HigherReconstruction.HHPrimitive.COS HigherReconstruction.Periodic PeriodFold Fibre.MF
attribute [local instance] Period.totalRing Period.totalAlg Period.totalModule
  Period.foldRing Period.foldAlg Period.foldModule
variable {L : AlgebraDG K} (p : Presented D) (hilb : MOV.Hilbert D)
  (path : Zigzag (Roll.L K b.U.mf) L)

theorem pinned (a : McKayClass K A) (r : K) (hr : r*r = -1) :
    (b.U.exhibit b.φ b.match_disk path p hilb b.θ b.j).Pinned := by
  obtain ⟨arm,_,move,_,_⟩ := b.unit_result p hilb
  have q := spin_exchange a r hr b.omega arm
  refine ⟨b.reads.1,b.reads.2.2.1,b.reads.2.2.2,?_⟩
  intro i
  change b.unit.val * b.X.i (D.E i) = b.X.i (D.E (MOV.reflect i)) * b.unit.val
  rw [←q]
  exact move i

#print axioms pinned
end MarkedComparison

end Reduction

end GeometryMap
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

