import HigherReconstruction.HQBridge
import HigherReconstruction.HQGenerator

/-!
# Surface data give a single marked shift valid after every dg chart comparison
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


open HigherReconstruction.HHPrimitive.COS HigherReconstruction.Periodic PeriodFold Fibre.MF
attribute [local instance] Period.totalRing Period.totalAlg Period.totalModule
  Period.foldRing Period.foldAlg Period.foldModule

open HigherReconstruction.HHPrimitive Simples
theorem SurfaceData.pinned (h : SurfaceData s A) (a : McKayClass K A)
    (p : Presented D) (hilb : MOV.Hilbert D) (base : Block.RootCondition K) :
    ∃ b : MarkedComparison s A D, ∀ {L : AlgebraDG K}
      (path : Zigzag (Roll.L K b.U.mf) L),
      (b.U.exhibit b.φ b.match_disk path p hilb b.θ b.j).Pinned := by
  obtain ⟨r,hr⟩ := Odd.squares base (-1)
  rw [pow_two] at hr
  obtain ⟨b⟩ := h.marked_comparison a p
  exact ⟨b,fun path => b.pinned p hilb path a r hr⟩

#print axioms SurfaceData.pinned

end Reduction

end GeometryMap
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

