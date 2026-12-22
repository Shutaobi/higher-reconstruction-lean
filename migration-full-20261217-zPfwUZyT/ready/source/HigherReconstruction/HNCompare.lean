import HigherReconstruction.HNData

/-!
# Actual completed comparison from the five Čech columns and ordinary McKay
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

theorem SurfaceData.marked_comparison (h : SurfaceData s A) (a : McKayClass K A)
    (p : Presented D) : Nonempty (MarkedComparison s A D) := by
  obtain ⟨U,φ,q,θ,e,z,m,w,d,_,hz,marks,kz⟩ := h.both_fibres a.orbit p
  obtain ⟨σ,inv,act,j,words⟩ := U.project_shift a e
    (fun i => (U.mf.cut (actual K)).flip.cycles (z i)) kz
  exact ⟨⟨U,φ,q,θ,e,z,m,w,d,hz,marks,kz,σ,inv,act,j,words⟩⟩

#print axioms SurfaceData.marked_comparison

end Reduction

end GeometryMap
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

