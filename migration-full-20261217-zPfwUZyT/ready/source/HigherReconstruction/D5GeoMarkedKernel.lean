import HigherReconstruction.D5GeoMarkedExhibit
import HigherReconstruction.D5GeoOddDual

/-! The IW dual-side quotient on this germ kills precisely the finite-length
part. The ordinary marking fixes the parameter, hence fixes the quotient. -/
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

omit [CharZero K] [Module (S K) M] [IsScalarTower (S K) (Local.BaseRing c) M] in
include markφ in
theorem parameter_eq :
    (build (Disk.separated c)).q (φ (algebraMap (Local.BaseRing c) (Stable (Local.BaseRing c) M)
      (Local.time c))) =
    algebraMap (ResidueDual.O K) (Red K (Disk.Quot c)) PowerSeries.X := by
  have e := markφ.2.2 PowerSeries.X
  rw [scalarAt,Section.axis_X] at e
  exact (congrArg (build (Disk.separated c)).q e).trans ((build (Disk.separated c)).scalar _)

def dualQ : Stable (Local.BaseRing c) U.frame.syz → Red K (Disk.Quot c) := by
  letI := compatibleScalars (K:=K) (M:=M) (Local.BaseRing c)
  exact fun z => U.frame.dualQ φ (build (Disk.separated c)) z

theorem dualQ_onto : Function.Surjective (U.dualQ φ) := by
  letI := compatibleScalars (K:=K) (M:=M) (Local.BaseRing c)
  exact U.frame.dualQ_onto φ (build (Disk.separated c))

include markφ in
theorem dualQ_kernel (z : Stable (Local.BaseRing c) U.frame.syz) :
    U.dualQ φ z=0 ↔ ∃ n : ℕ, Matlis.Killed ((IsLocalRing.maximalIdeal (Local.BaseRing c))^n) z := by
  letI := compatibleScalars (K:=K) (M:=M) (Local.BaseRing c)
  exact U.frame.dualQ_kernel φ (build (Disk.separated c)) (Local.time c)
    (t_max c) (parameter_eq φ markφ) z


end Model
end Reduction
end GeometryMap
end Transfer
end Moment
end HigherReconstruction.D5Contact.Formal.Geometry
