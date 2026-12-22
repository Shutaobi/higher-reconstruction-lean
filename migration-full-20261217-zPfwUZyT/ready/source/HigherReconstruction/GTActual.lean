import HigherReconstruction.GTModel
import HigherReconstruction.GTModule

/-!
# Exact ring and module restriction to the literal completed D₅ surface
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
set_option maxHeartbeats 4500000

open FiniteQuotient.Recognition.Periodic
attribute [local instance] local_ring noeth

namespace Reduction

attribute [local instance] Fibre.MF.scalars

def overRing (c : K) : Local.BaseRing c →ₐ[K] centralRing K :=
  (Fibre.actual K).onRing (Fibre.specialise c)

theorem ring_onto (c : K) : Function.Surjective (overRing c) :=
  (Fibre.actual K).onRing_onto (Fibre.specialise c)

theorem ring_kernel (x : Local.BaseRing c) :
    overRing c x = 0 ↔ ∃ y, Local.time c * y = x :=
  (Fibre.actual K).onRing_ker (Fibre.specialise c) x

variable [Module (S K) M] [IsScalarTower (S K) (Local.BaseRing c) M]
open Chart
namespace Model
variable (U : Model c M)

omit [Module K M] [IsScalarTower K (Local.BaseRing c) M]


def over (q : U.actualCut) :
    M →ₛₗ[(overRing c).toRingHom] U.surface.Coker := by
  letI : Module (Fibre.RingOf (H_c c)) M := inferInstanceAs (Module (Local.BaseRing c) M)
  letI : IsScalarTower (S K) (Fibre.RingOf (H_c c)) M :=
    inferInstanceAs (IsScalarTower (S K) (Local.BaseRing c) M)
  exact q.over (Fibre.specialise c)

theorem over_onto (q : U.actualCut) : Function.Surjective (U.over q) := q.onto

theorem over_kernel (q : U.actualCut) (x : M) :
    U.over q x = 0 ↔ ∃ y, Local.time c • y = x := by
  letI : Module (Fibre.RingOf (H_c c)) M := inferInstanceAs (Module (Local.BaseRing c) M)
  letI : IsScalarTower (S K) (Fibre.RingOf (H_c c)) M :=
    inferInstanceAs (IsScalarTower (S K) (Local.BaseRing c) M)
  exact q.over_zero (Fibre.specialise c) x

theorem over_action (q : U.actualCut) (z : U.mf.ZE K) (x : M) :
    U.over q (U.frame.act z x) =
      U.zeroFrame.act ((U.mf.cut (Fibre.actual K)).flip.cycles z) (U.over q x) :=
  U.commutes q z x

#print axioms over
#print axioms over_kernel
#print axioms over_action
end Model

end Reduction

end GeometryMap
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

