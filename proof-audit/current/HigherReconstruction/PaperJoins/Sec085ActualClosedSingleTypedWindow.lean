import HigherReconstruction.PaperJoins.Sec085ActualClosedSideOwnOrbitLineAndNCCRInputs
import HigherReconstruction.PaperJoins.Sec085DirectActualAllMarkingsOwnMinimalTernary
import HigherReconstruction.D5GeoKernelChoice

/-! Name the literal original first Postnikov window of ONE actual H_c
ordinary source. The typed AlgebraDG definition prevents repeated large
dependent elaboration of both signed window constructions in a paired
theorem header. -/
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
variable [Nontrivial ((Standard.C (Local.BaseRing c) M).A K)]

def actualClosedWindow85 : AlgebraDG K :=
  window (closedActualW85 (K:=K) (c:=c) (M:=M))

#print axioms actualClosedWindow85
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk
end
