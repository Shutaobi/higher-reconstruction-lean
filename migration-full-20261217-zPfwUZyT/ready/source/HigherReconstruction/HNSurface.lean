import HigherReconstruction.HKOrbit
import HigherReconstruction.HLLabels

/-!
# Exact marked conjugacy for the actual reduced factorization of the threefold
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

namespace Model
variable (U : Model c M)
omit [Module K M] [IsScalarTower K (Local.BaseRing c) M]

theorem project_shift (a : McKayClass K A)
    (e : U.surface.Coker ≃ₗ[centralRing K] (∀ i, A i)) (z : V → U.reduced.ZE K)
    (hz : ∀ i v j, e (U.zeroFrame.act (z i) v) j = if j=i then e v j else 0) :
    ∃ σ : Equiv.Perm V, Function.Involutive σ ∧ Action (centralRing K) A σ ∧
      ∃ j, U.reduced.Marked z σ j := by
  obtain ⟨σ,inv,act,C,w⟩ := surface_action a
  obtain ⟨j,hj⟩ := U.zeroFrame.marked (K:=K) (B:=fun i => (C i).B)
    (C:=fun i => Fin (C i).n → centralRing K) e σ
    (fun i => (C i).p) (fun i => Classical.choice (w i)) z hz
  exact ⟨σ,inv,act,⟨j.a,j.b,j.ab,j.ba⟩,hj⟩

#print axioms project_shift
end Model

end Reduction

end GeometryMap
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

