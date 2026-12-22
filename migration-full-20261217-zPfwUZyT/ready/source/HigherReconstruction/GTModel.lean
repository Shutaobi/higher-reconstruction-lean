import HigherReconstruction.GTAction
import HigherReconstruction.GRCentral

/-!
# Action of actual threefold representatives on the actual central surface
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
set_option maxHeartbeats 3500000

open FiniteQuotient.Recognition.Periodic
attribute [local instance] local_ring noeth

namespace Reduction
open Chart
attribute [local instance] Fibre.MF.scalars

abbrev centralRing (K : Type u) [Field K] := Fibre.RingOf (Surface.surf : Ring3 K)

theorem surf_regular (K : Type u) [Field K] [CharZero K] :
    Function.Injective ((Surface.surf : Ring3 K) * ·) := by
  letI : IsDomain (Ring3 K) := NoZeroDivisors.to_isDomain _
  exact fun _ _ e => mul_left_cancel₀ Surface.surface_nonzero e

variable [Module (S K) M] [IsScalarTower (S K) (Local.BaseRing c) M]
open Chart
namespace Model
variable (U : Model c M)

omit [Module K M] [IsScalarTower K (Local.BaseRing c) M]

abbrev frame : Fibre.Frame (h:=equation c) U.mf M := ⟨U.e,U.first⟩

abbrev zeroFrame := U.surface.frame (surf_regular K)

theorem commutes (q : U.actualCut) (z : U.mf.ZE K) (x : M) :
    q.π (U.frame.act z x) =
      U.zeroFrame.act ((U.mf.cut (Fibre.actual K)).flip.cycles z) (q.π x) :=
  U.frame.act_cut (Fibre.actual K) q (Fibre.specialise c) (surf_regular K) z x

abbrev onSurface := U.surface.cokerClasses K (surf_regular K)

#print axioms commutes
#print axioms onSurface

end Model

end Reduction

end GeometryMap
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

