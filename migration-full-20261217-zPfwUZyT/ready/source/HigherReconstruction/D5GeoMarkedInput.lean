import HigherReconstruction.D5GeoMarkedExhibit
import HigherReconstruction.D5GeoOddDual

/-!
Tie IW to the actual specified hypersurface slice, rather than an
unspecified comparison with some stable Hom over some local ring.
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

abbrev support := Fibre.Frame.supportChart φ (build (Disk.separated c)) (residual c)

abbrev input : Type (u+1) := by
  letI := compatibleScalars (K:=K) (M:=M) (Local.BaseRing c)
  exact U.frame.IWInput φ (build (Disk.separated c)) (residual c)

def duality (I : U.input φ) :
    let z := U.exhibit φ markφ path p m θ x
    ResidueDual.Chart.Duality (build (Disk.separated c)) (support φ)
      (z.period.folded z.label).actions := by
  letI := compatibleScalars (K:=K) (M:=M) (Local.BaseRing c)
  exact U.frame.foldedDuality (Graded.path path) φ (build (Disk.separated c)) (residual c) I

theorem duality_rep (I : U.input φ) (w : U.mf.ZU K) :
    (U.duality φ markφ path p m θ x I).booth
      ((Roll.models (U.markedEven φ) (Graded.path path)).odd.q w) =
      Fibre.Through.descend (U.frame.oddAct U.frame.opposite w) := by
  letI := compatibleScalars (K:=K) (M:=M) (Local.BaseRing c)
  exact U.frame.folded_rep (Graded.path path) φ (build (Disk.separated c)) (residual c) I w


end Model
end Reduction
end GeometryMap
end Transfer
end Moment
end HigherReconstruction.D5Contact.Formal.Geometry
