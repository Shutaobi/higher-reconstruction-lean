import HigherReconstruction.D5GeoMarkedResidue

/-! The actual two matrix factorizations and their fixed ordinary markings
give an exhibit; no folded rings, parity classes or products are input. -/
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


def exhibit : Disk.Exhibit c L where
  S := S K
  T := Ring3 K
  cut := Fibre.actual K
  f := H_c c
  m := U.m
  n := U.n
  F := U.mf
  mark := U.markedEven φ
  time := U.marked_time φ markφ
  path := path
  P := P
  D := D
  presentation := p
  hilbert := m
  special := U.reducedEven.transport θ
  shift := x

theorem exhibit_mark (z : U.mf.ZE K) :
    (U.exhibit φ markφ path p m θ x).label.label
      (path.equiv 0 ((Roll.classesE K U.mf (i:=0) rfl).q z)) =
    φ (Ideal.Quotient.mk (freeIdeal (Local.BaseRing c) M) (U.frame.act z)) :=
  (U.exhibit φ markφ path p m θ x).mark_eq z


end Model
end Reduction
end GeometryMap
end Transfer
end Moment
end HigherReconstruction.D5Contact.Formal.Geometry
