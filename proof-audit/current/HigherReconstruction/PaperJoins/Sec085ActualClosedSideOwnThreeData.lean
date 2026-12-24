import HigherReconstruction.PaperJoins.Sec085ActualClosedSideOwnOrbitLineAndNCCRInputs
import HigherReconstruction.D5GeoKernelFull
import HigherReconstruction.PeifferNCCRInput

/-! The dimension-three data and its COS envelope on ONE actual side only.
The data are constructed from its own coefficient, period and Inputs (no
new presentation/transfer or independent auxiliary module). -/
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
open scoped TensorProduct
universe u
set_option autoImplicit false
set_option maxRecDepth 12500
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
variable {K : Type u} [Field K] [CharZero K] {c : K}
variable {M : Type u} [AddCommGroup M] [Module (Local.BaseRing c) M] [Module K M]
  [IsScalarTower K (Local.BaseRing c) M]
variable [Module (S K) M] [IsScalarTower (S K) (Local.BaseRing c) M]
variable {s : Symbols (Stable (Local.BaseRing c) M)}
variable {A : V→Type u} [∀ i,AddCommGroup (A i)] [∀ i,Module (centralRing K) (A i)]
variable {P : Type u} [Ring P] [Algebra K P] {D : Diagram (0 : Weyl.Vec K) P}
variable [Nontrivial ((Standard.C (Local.BaseRing c) M).A K)]
local notation "W₀" => closedActualW85 (K:=K) (c:=c) (M:=M)
variable [Module.Finite (Local.BaseRing c) (Module.End (Local.BaseRing c) (Local.BaseRing c × M))]
variable {b : MarkedComparison s A D} {p : Presented D} {hilb : MOV.Hilbert D}
variable (x : ActualClosedSide85 b p hilb) (r : Result c M)
variable (u₁ : (balanced ((Standard.C (Local.BaseRing c) M).data K)).Choice)

def actualClosedSideThree85 (base : Block.RootCondition K) :
    COS.ThreeData (PeifferBar.Adjoined.presentation W₀) :=
  PeifferBar.Adjoined.three W₀ (Local.BaseRing c) (x.coefficient r u₁)
    (actualClosedSideNCCRInputs85 x) base (MarkedData.actual_residue c)

theorem actualClosedSideThreeEnvelope85 (base : Block.RootCondition K)
    (cos : COS.HasEnvelope x.nccr.transfer.M x.nccr.transfer.m) :
    COS.HasEnvelope (actualClosedSideThree85 x r u₁ base).M
      (actualClosedSideThree85 x r u₁ base).m := by
  -- Adjoined.three returns transfer.build; its M,m are that same transfer's fields.
  change COS.HasEnvelope x.nccr.transfer.M x.nccr.transfer.m
  exact cos

#print axioms actualClosedSideThree85
#print axioms actualClosedSideThreeEnvelope85
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk
end
