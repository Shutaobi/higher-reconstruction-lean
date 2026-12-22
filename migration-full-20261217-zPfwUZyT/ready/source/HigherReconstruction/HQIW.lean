import HigherReconstruction.HQSurface
import HigherReconstruction.D5GeoMarkedInput

/-!
# The chosen lift via the IW maps on the actual frame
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
theorem SurfaceData.pinned_iw {F : Type u} [Field F] [Algebra (Base K) F]
    (h : SurfaceData s A) (a : McKayClass K A)
    (p : Presented D) (hilb : MOV.Hilbert D) (base : Block.RootCondition K)
    (inj : Function.Injective (algebraMap (Base K) F)) (roots : Block.RootCondition F)
    (cb : CB F) (euler : CBK F) :
    ∃ b : MarkedComparison s A D, ∀ {L : AlgebraDG K}
      (path : Zigzag (Roll.L K b.U.mf) L),
      let z := b.U.exhibit b.φ b.match_disk path p hilb b.θ b.j
      z.Pinned ∧ (b.U.input b.φ → ∃ w, z.Chosen w) := by
  obtain ⟨b,bp⟩ := h.pinned a p hilb base
  refine ⟨b,fun path => ⟨bp path,fun I => ?_⟩⟩
  exact ((bp path).chosen inj roots cb euler
    (Disk.dual (b.U.duality b.φ b.match_disk path p hilb b.θ b.j I))).1

#print axioms SurfaceData.pinned_iw

end Reduction

end GeometryMap
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

