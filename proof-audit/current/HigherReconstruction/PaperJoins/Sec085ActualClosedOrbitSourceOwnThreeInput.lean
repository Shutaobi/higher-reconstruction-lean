import HigherReconstruction.PaperJoins.Sec085ActualClosedSideTypedOrbitSource
import HigherReconstruction.PaperJoins.Sec085ActualClosedSideOwnThreeData
import HigherReconstruction.PaperJoins.Sec085GenericOrbitSourceOwnThreeNoWindow

/-! The actual one-side typed orbit source uses the full original
algebra and the actual ThreeData already constructed from its own
coefficients and period. The ordinary base finite quotient and
residue are encoded with the identical actual source, not an
independent base or marking. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk
open GenericDoubleRoot Singular Ordered Odd ResidueDual ResidueDual.Series
open HigherReconstruction.HHPrimitive HigherReconstruction.HHPrimitive.COS
open HigherReconstruction.Periodic PeriodFold
open HHPrimitive Simples Transfer Fibre.MF
open FiniteQuotient FiniteQuotient.Standard Transfer.GeometryMap Transfer.GeometryMap.Reduction
open PeifferBar PeifferBar.Adjoined PeifferBar.Adjoined.MinimalIngress PeifferLinear PeifferBridge TwoTerm
open Fibre.McKay IsLocalRing
attribute [local instance] Ordered.scalars tower
attribute [local instance] Period.totalRing Period.totalAlg Period.totalModule
  Period.foldRing Period.foldAlg Period.foldModule
attribute [local instance] Transfer.disk_finite fibre Surface.ring Surface.alg Surface.uring Surface.ualg
attribute [local instance] Fibre.MF.scalars local_ring noeth
attribute [local instance] Exhibit.sring Exhibit.tring Exhibit.salg Exhibit.talg Exhibit.ring Exhibit.alg
attribute [local instance] Series.isLocal Series.isNoetherian MarkedData.complete
universe u
set_option autoImplicit false
set_option maxRecDepth 12500
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 120000
variable {K : Type u} [Field K] [CharZero K] {c : K}
variable {M : Type u} [AddCommGroup M] [Module (Local.BaseRing c) M] [Module K M]
  [IsScalarTower K (Local.BaseRing c) M]
variable [Module (S K) M] [IsScalarTower (S K) (Local.BaseRing c) M]
variable {s : Symbols (Stable (Local.BaseRing c) M)}
variable {A : V→Type u} [∀ j,AddCommGroup (A j)] [∀ j,Module (centralRing K) (A j)]
variable {P : Type u} [Ring P] [Algebra K P] {D : Diagram (0 : Weyl.Vec K) P}
variable [Nontrivial ((Standard.C (Local.BaseRing c) M).A K)]
variable {b : MarkedComparison s A D} {p : Presented D} {hilb : MOV.Hilbert D}
variable (x : ActualClosedSide85 b p hilb) (r : Result c M)
variable (u₁ : (balanced ((Standard.C (Local.BaseRing c) M).data K)).Choice)

def actualClosedFull85 : AlgebraDG K :=
  full (closedActualW85 (K:=K) (c:=c) (M:=M))

theorem actualClosedOrbitSourceFull85 :
    (actualClosedOrbitSource85 x r u₁).Full =
      actualClosedFull85 (K:=K) (c:=c) (M:=M) := rfl

variable [Module.Finite (Local.BaseRing c) (Module.End (Local.BaseRing c) (Local.BaseRing c × M))]

def actualClosedOrbitThreeInput85 (base : Block.RootCondition K) :
    First.ActualOrbitSource85.ThreeInput (actualClosedOrbitSource85 x r u₁) :=
  First.ActualOrbitSource85.threeInputOfOwnQuotient (T:=Local.BaseRing c)
    (closedActualW85 (K:=K) (c:=c) (M:=M))
    (actualClosedPack85 b) (Model.support b.φ) u₁ (x.coefficient r u₁)
    (actualClosedSideThree85 x r u₁ base) (MarkedData.actual_residue c)

#print axioms actualClosedFull85
#print axioms actualClosedOrbitSourceFull85
#print axioms actualClosedOrbitThreeInput85
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk
end
