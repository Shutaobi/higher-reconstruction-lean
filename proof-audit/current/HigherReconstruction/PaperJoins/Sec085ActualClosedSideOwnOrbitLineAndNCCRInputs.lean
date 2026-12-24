import HigherReconstruction.PaperJoins.Sec085ActualClosedSideWithoutLegacyMarkedData
import HigherReconstruction.PaperJoins.Sec085DirectActualAllMarkingsOwnMinimalTernary

/-! The genuine one-side orbit line and NCCR input, defined on the
same actual ClosedSide coefficients and period. The dependent line
and Inputs types are checked separately on each side; no additional
choice, evaluation or equivalence is supplied. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk
open GenericDoubleRoot Singular Ordered Odd ResidueDual ResidueDual.Series
open HigherReconstruction.HHPrimitive HigherReconstruction.HHPrimitive.COS
open HigherReconstruction.Periodic PeriodFold
open HHPrimitive Simples Transfer Fibre.MF
open FiniteQuotient FiniteQuotient.Standard Transfer.GeometryMap Transfer.GeometryMap.Reduction
open PeifferBar PeifferBar.Adjoined PeifferBar.Adjoined.MinimalIngress PeifferLinear PeifferBridge TwoTerm
open Fibre.McKay
attribute [local instance] Ordered.scalars tower
attribute [local instance] Period.totalRing Period.totalAlg Period.totalModule
  Period.foldRing Period.foldAlg Period.foldModule
attribute [local instance] Transfer.disk_finite fibre Surface.ring Surface.alg Surface.uring Surface.ualg
attribute [local instance] Fibre.MF.scalars local_ring noeth
attribute [local instance] Exhibit.sring Exhibit.tring Exhibit.salg Exhibit.talg Exhibit.ring Exhibit.alg
attribute [local instance] Series.isLocal Series.isNoetherian
open scoped TensorProduct
universe u
set_option autoImplicit false
set_option maxRecDepth 12000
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
attribute [local instance] MarkedData.complete
variable {b : MarkedComparison s A D} {p : Presented D} {hilb : MOV.Hilbert D}
variable (x : ActualClosedSide85 b p hilb) (r : Result c M)
variable (u₁ : (balanced ((Standard.C (Local.BaseRing c) M).data K)).Choice)

def actualClosedSideOrbitLine85
    {B : Type u} [Ring B] [Algebra K B] (J : Pack K B)
    (α : ((Standard.C (Local.BaseRing c) M).A K)≃ₐ[K]B) :
    First.Subs J :=
  First.line W₀ (actualClosedPack85 b) (x.coefficient r u₁) u₁ J α

def actualClosedSideNCCRInputs85 :
    Inputs W₀ (Local.BaseRing c) :=
  x.nccr.inputs

#print axioms actualClosedSideOrbitLine85
#print axioms actualClosedSideNCCRInputs85
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk
end
