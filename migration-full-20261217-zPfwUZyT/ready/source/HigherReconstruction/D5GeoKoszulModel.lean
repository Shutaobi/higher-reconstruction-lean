import HigherReconstruction.D5GeoKoszulFrame
import HigherReconstruction.D5GeoIWMarked
import HigherReconstruction.GNResult

/-!
The actual three elements are displacement in Y, displacement in Z,
then time. `Result` is the geometry output before passing to the
chosen matrix-factorization model.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Moment
namespace Transfer
open Edge Disk GenericDoubleRoot Singular Affine
attribute [local instance] Disk.Ordered.scalars Disk.tower
universe u
variable {K : Type u} [Field K] {c : K}
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 650000
set_option maxRecDepth 6500
open FiniteQuotient FiniteQuotient.Standard Cech BalancedModel

namespace GeometryMap
variable [CharZero K] {M : Type u} [AddCommGroup M] [Module (Local.BaseRing c) M]
    [Module K M] [IsScalarTower K (Local.BaseRing c) M]

open FiniteQuotient.Recognition.Periodic
attribute [local instance] local_ring noeth

namespace Reduction
attribute [local instance] Fibre.MF.scalars

variable [Module (S K) M] [IsScalarTower (S K) (Local.BaseRing c) M]
open Chart
namespace Model
variable (U : Model c M)

open HigherReconstruction.HHPrimitive.COS HigherReconstruction.Periodic PeriodFold Fibre.MF
attribute [local instance] Period.totalRing Period.totalAlg Period.totalModule
  Period.foldRing Period.foldAlg Period.foldModule
attribute [local instance] Transfer.disk_finite Disk.fibre
variable {L A : AlgebraDG K}
    {s : Symbols (Stable (Local.BaseRing c) M)}
    (φ : Stable (Local.BaseRing c) M ≃ₐ[K] Disk.Quot c)
    (markφ : Matches s φ)
    (path : Zigzag (Roll.L K U.mf) L)
    {P : Type u} [Ring P] [Algebra K P]
    {D : Diagram (0 : Weyl.Vec K) P}
    (p : Presented D) (m : MOV.Hilbert D)
    (θ : Stable (centralRing K) U.surface.Coker ≃ₐ[K] P)
    (x : U.reduced.Shift K)

open ResidueDual ResidueDual.Series

omit [Module K M] [IsScalarTower K (Local.BaseRing c) M] in
theorem fourThree (out : Result c M) : U.frame.FourThree :=
  U.frame.fourThree_of_regular (p:=Local.dy c) (q:=Local.dz c) (r:=Local.time c)
    (Local.in_maximal c) out.2.2.1.1.1 out.2.2.2.2.1.1.1

def fromRegularity (fixed : Matches s φ) (out : Result c M)
    (iw : U.arInput φ) (ld : dualityInput φ) : U.input φ :=
  U.fromCitations φ fixed (U.fourThree out) iw ld

end Model
end Reduction
end GeometryMap
end Transfer
end Moment
end HigherReconstruction.D5Contact.Formal.Geometry
