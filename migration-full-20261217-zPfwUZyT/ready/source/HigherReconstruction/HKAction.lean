import HigherReconstruction.HKDepth
import HigherReconstruction.HJClass

/-!
# The syzygy action on the five named indecomposable surface modules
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

abbrev McKayClass (K : Type u) [Field K] (A : V → Type u)
    [∀ i, AddCommGroup (A i)] [∀ i, Module (centralRing K) (A i)] :=
  Classification (centralRing K) A

theorem surface_action (a : McKayClass K A) :
    ∃ σ : Equiv.Perm V, Function.Involutive σ ∧ Action (centralRing K) A σ ∧
      ∃ C : ∀ i, Cycle (centralRing K) (A i),
        ∀ i, Nonempty (Fibre.StablePair (centralRing K) (A (σ i)) (C i).B) := by
  letI : IsDomain (Ring3 K) := NoZeroDivisors.to_isDomain _
  letI := ring3_noeth (K:=K)
  let c : K := 0
  exact a.involution (Fibre.hyp Surface.surf (surf_regular K)) ring3_params
    (central_pair c) (central_max (Local.in_maximal c (Local.dy c) (by simp)))
    (central_max (Local.in_maximal c (Local.dz c) (by simp)))

#print axioms McKayClass
#print axioms surface_action

end Reduction

end GeometryMap
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

