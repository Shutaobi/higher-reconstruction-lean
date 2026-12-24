import HigherReconstruction.PaperJoins.Sec085ActualClosedSingleTypedWindow
import HigherReconstruction.PaperJoins.Sec085GenericActualOrbitSource

/-! The one actual closed side becomes a bare typed orbit source without
choosing a new algebra, pack, support or balanced section. Its ordinary
carrier, first window, and every marked line are literally the existing
ones. All bridges are single-sided definitional checks. -/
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

def actualClosedOrbitSource85 : First.ActualOrbitSource85 K :=
  First.ActualOrbitSource85.ofData
    (closedActualW85 (K:=K) (c:=c) (M:=M))
    (actualClosedPack85 b) (Model.support b.φ) u₁ (x.coefficient r u₁)

theorem actualClosedOrbitSourceOrdinary85 :
    (actualClosedOrbitSource85 x r u₁).Ordinary =
      ((Standard.C (Local.BaseRing c) M).A K) := rfl

theorem actualClosedOrbitSourceWindow85 :
    (actualClosedOrbitSource85 x r u₁).Window =
      actualClosedWindow85 (K:=K) (c:=c) (M:=M) := rfl

theorem actualClosedOrbitSourceLine85
    {R : Type u} [Ring R] [Algebra K R] (J : Pack K R)
    (α : (actualClosedOrbitSource85 x r u₁).Ordinary ≃ₐ[K] R) :
    (actualClosedOrbitSource85 x r u₁).line J α =
      actualClosedSideOrbitLine85 x r u₁ J α := rfl

#print axioms actualClosedOrbitSource85
#print axioms actualClosedOrbitSourceOrdinary85
#print axioms actualClosedOrbitSourceWindow85
#print axioms actualClosedOrbitSourceLine85
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk
end
