import HigherReconstruction.PaperJoins.Sec085ActualClosedOrbitSourceOwnThreeInput

/-! A typed envelope on the one actual ThreeData, already formed from
that side's own NCCR inputs. Name the envelope on abstract ThreeData
and the abstract OrbitSource package first, so no raw concrete End
instance is re-synthesized from an envelope header. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.First
open HHPrimitive HHPrimitive.COS PeifferBar PeifferBar.Adjoined PeifferLinear PeifferBridge TwoTerm
universe u
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
variable {W : HAdjoin.Data k Λ} [Nontrivial W.words.fragment.H0]

def typedThreeEnvelope85 (a : COS.ThreeData (presentation W)) : Prop :=
  COS.HasEnvelope a.M a.m

def typedOrbitThreeEnvelope85 {X : First.ActualOrbitSource85 k}
    (a : First.ActualOrbitSource85.ThreeInput X) : Prop :=
  COS.HasEnvelope a.data.M a.data.m

end HigherReconstruction.D5Contact.Formal.Geometry.First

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

variable [Module.Finite (Local.BaseRing c) (Module.End (Local.BaseRing c) (Local.BaseRing c × M))]

theorem actualClosedOrbitThreeEnvelope85 (base : Block.RootCondition K)
    (cos : First.typedThreeEnvelope85 (actualClosedSideThree85 x r u₁ base)) :
    First.typedOrbitThreeEnvelope85 (actualClosedOrbitThreeInput85 x r u₁ base) :=
  cos

#print axioms First.typedThreeEnvelope85
#print axioms First.typedOrbitThreeEnvelope85
#print axioms actualClosedOrbitThreeEnvelope85
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk
end
