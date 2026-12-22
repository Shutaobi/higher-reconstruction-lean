import HigherReconstruction.D5GeoIWSpecial
import HigherReconstruction.D5GeoMarkedKernel
import HigherReconstruction.D5GeoMarkedInput

/-!
Separate statements at the chosen D₅ model. The target is the
quotient by finite-length elements of the dual stable endomorphism
algebra. Time and the induced R-algebra structure come from the
same fixed marking used by the periodic construction.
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

abbrev dualityInput := Fibre.Frame.LocalDuality φ (build (Disk.separated c)) (residual c)

abbrev arInput : Type u := by
  letI := compatibleScalars (K:=K) (M:=M) (Local.BaseRing c)
  exact U.frame.AR φ (build (Disk.separated c))

include markφ in
theorem reads_reduced :
    letI := compatibleScalars (K:=K) (M:=M) (Local.BaseRing c)
    U.frame.ReducedDual φ (build (Disk.separated c)) := by
  letI := compatibleScalars (K:=K) (M:=M) (Local.BaseRing c)
  exact U.frame.reducedDual φ (build (Disk.separated c))
    (Local.time c) (t_max c) (parameter_eq φ markφ)

def fromCitations (fixed : Matches s φ) (f : U.frame.FourThree)
    (iw : U.arInput φ) (ld : dualityInput φ) : U.input φ := by
  letI := compatibleScalars (K:=K) (M:=M) (Local.BaseRing c)
  exact U.frame.byCitations φ (build (Disk.separated c)) (residual c) f
    (U.reads_reduced φ fixed) iw ld


end Model
end Reduction
end GeometryMap
end Transfer
end Moment
end HigherReconstruction.D5Contact.Formal.Geometry
