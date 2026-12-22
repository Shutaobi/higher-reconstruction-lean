import HigherReconstruction.HIIdentify

/-!
# The surface ordinary comparison needs no extra McKay hypothesis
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


theorem ordinary_surface (h : DataOn s) (p : Presented D) :
    ∃ (U : Model c M) (φ : Stable (Local.BaseRing c) M ≃ₐ[K] Disk.Quot c)
      (θ : Stable (centralRing K) U.surface.Coker ≃ₐ[K] P),
      Matches s φ ∧ U.Reads φ D θ := by
  obtain ⟨U,φ,q,m,_⟩ := marked_models h
  obtain ⟨θ,hθ⟩ := U.identifies q (after_deletion h).1 m p
  exact ⟨U,φ,θ,m,hθ⟩

#print axioms ordinary_surface

end Reduction

end GeometryMap
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

