import HigherReconstruction.PaperJoins.Sec085ActualOneSideOwnMinimalFibreAndTernary

/-! Choose the actual source's balanced section from its own
minimal LH fibre, not from an independent balanced-choice input.
The ordinary source and coefficient chart remain the same. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.First
open HHPrimitive PeifferBar PeifferBar.Adjoined PeifferBar.Adjoined.MinimalIngress
open PeifferLinear PeifferBridge TwoTerm
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 100000
universe u
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
variable (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]

def ownLHChoiceType85 := (balanced W).Choice

def ownLHChoiceOfTypedFibre85
    (F : Anchor.Local.Fibre (originalPeifferCoordinates51 W)) :
    ownLHChoiceType85 W :=
  originalLHPeifferChoice53 W F

end HigherReconstruction.D5Contact.Formal.Geometry.First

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
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 100000
variable {K : Type u} [Field K] [CharZero K] {c : K}
variable {M : Type u} [AddCommGroup M] [Module (Local.BaseRing c) M] [Module K M]
  [IsScalarTower K (Local.BaseRing c) M]
variable [Module (S K) M] [IsScalarTower (S K) (Local.BaseRing c) M]
variable {s : Symbols (Stable (Local.BaseRing c) M)}
variable {A : V→Type u} [∀ i,AddCommGroup (A i)] [∀ i,Module (centralRing K) (A i)]
variable {P : Type u} [Ring P] [Algebra K P] {D : Diagram (0 : Weyl.Vec K) P}
variable [Nontrivial ((Standard.C (Local.BaseRing c) M).A K)]
local notation "W₀" => closedActualW85 (K:=K) (c:=c) (M:=M)

def actualClosedOwnLHChoice85 (lh : Anchor.Local.LHInput K) :=
  First.ownLHChoiceOfTypedFibre85 (closedActualW85 (K:=K) (c:=c) (M:=M))
    (actualClosedOwnLHFibre85 (K:=K) (c:=c) (M:=M) lh)

#print axioms First.ownLHChoiceOfTypedFibre85
#print axioms actualClosedOwnLHChoice85
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk
end
