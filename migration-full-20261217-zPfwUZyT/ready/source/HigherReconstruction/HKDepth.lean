import HigherReconstruction.HKSurface
import HigherReconstruction.HEPair
import HigherReconstruction.HEExchange
import HigherReconstruction.GLTriple

/-!
# A regular pair on the actual central surface from the exact principal cut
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
open Fibre.FibreLift
attribute [local instance] central_local

theorem central_max {a : Local.BaseRing c} (ha : a ∈ maximalIdeal (Local.BaseRing c)) :
    overRing c a ∈ maximalIdeal (centralRing K) := by
  have h : Ideal.comap (overRing c).toRingHom (maximalIdeal (centralRing K)) =
      maximalIdeal (Local.BaseRing c) := eq_maximalIdeal
        (Ideal.comap_isMaximal_of_surjective _ (ring_onto c))
  exact show a ∈ Ideal.comap (overRing c).toRingHom (maximalIdeal (centralRing K)) from
    h.symm ▸ ha

theorem central_pair (c : K) :
    Fibre.FibreLift.Pair (overRing c (Local.dy c)) (overRing c (Local.dz c)) (centralRing K) := by
  letI : Module (Local.BaseRing c) (centralRing K) :=
    Module.compHom _ (overRing c).toRingHom
  let u : Local.BaseRing c →ₗ[Local.BaseRing c] centralRing K :=
    { toFun := overRing c
      map_add' := map_add _
      map_smul' := fun a b => map_mul (overRing c) a b }
  have pr : Principal (Local.time c) u := ⟨ring_onto c,fun a => ring_kernel a⟩
  have h := time_first (Local.in_maximal c (Local.dy c) (by simp))
    (Local.in_maximal c (Local.dz c) (by simp)) (Local.depth_three c)
  have q := pr.regular h
  exact ⟨q.first,q.second⟩

#print axioms central_max
#print axioms central_pair

end Reduction

end GeometryMap
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

