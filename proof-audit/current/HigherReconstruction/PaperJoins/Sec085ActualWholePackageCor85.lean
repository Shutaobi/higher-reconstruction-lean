import HigherReconstruction.PaperJoins.Sec085ActualClosedOrbitOwnLHTernary
import HigherReconstruction.PaperJoins.Sec085ActualClosedSidesGradedBoothPair
import HigherReconstruction.PaperJoins.Sec085ActualOwnGradedSidePacket
import HigherReconstruction.PaperJoins.Sec085GenericOrbitSourceAllMarkingsFromOwnNoFull
import HigherReconstruction.PaperJoins.Sec085ActualClosedOrbitSourceOwnThreeInput
import HigherReconstruction.PaperJoins.Sec085ActualClosedOrbitSourceOwnThreeEnvelope

/-! Package-typed Corollary 8.5 conclusion: exact actual graded Booth
pair, all marking orbits, both own normalized LH ternary carriers,
and no full path on the two literal sources. The marks are on the
named ordinary carriers of the actual one-sided packets, not raw
concrete quotient expressions repeated in a pair header. -/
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
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000
variable {K : Type u} [Field K] [CharZero K] {c d : K}
variable {M N : Type u} [AddCommGroup M] [Module (Local.BaseRing c) M] [Module K M]
  [IsScalarTower K (Local.BaseRing c) M] [Module (S K) M] [IsScalarTower (S K) (Local.BaseRing c) M]
  [AddCommGroup N] [Module (Local.BaseRing d) N] [Module K N]
  [IsScalarTower K (Local.BaseRing d) N] [Module (S K) N] [IsScalarTower (S K) (Local.BaseRing d) N]
variable {s : Symbols (Stable (Local.BaseRing c) M)} {t : Symbols (Stable (Local.BaseRing d) N)}
variable {A B : V→Type u} [∀ i,AddCommGroup (A i)] [∀ i,Module (centralRing K) (A i)]
  [∀ i,AddCommGroup (B i)] [∀ i,Module (centralRing K) (B i)]
variable {P Q : Type u} [Ring P] [Algebra K P] [Ring Q] [Algebra K Q]
  {D : Diagram (0 : Weyl.Vec K) P} {E : Diagram (0 : Weyl.Vec K) Q}
variable {a : MarkedComparison s A D} {a' : MarkedComparison t B E}
variable {p : Presented D} {p' : Presented E} {h : MOV.Hilbert D} {h' : MOV.Hilbert E}
variable [Nontrivial ((Standard.C (Local.BaseRing c) M).A K)]
  [Nontrivial ((Standard.C (Local.BaseRing d) N).A K)]
variable [Module.Finite (Local.BaseRing c) (Module.End (Local.BaseRing c) (Local.BaseRing c × M))]
  [Module.Finite (Local.BaseRing d) (Module.End (Local.BaseRing d) (Local.BaseRing d × N))]
variable (x : ActualClosedSide85 a p h) (y : ActualClosedSide85 a' p' h')
variable (ra : Result c M) (rb : Result d N)

variable (u₁ : (balanced ((Standard.C (Local.BaseRing c) M).data K)).Choice)
  (u₂ : (balanced ((Standard.C (Local.BaseRing d) N).data K)).Choice)


def actualCor85WholePackageOutcome85
    {R : Type u} [Ring R] [Algebra K R] (J : Pack K R)
    (α : (actualClosedOrbitSource85 x ra u₁).Ordinary ≃ₐ[K] R)
    (δ : (actualClosedOrbitSource85 y rb u₂).Ordinary ≃ₐ[K] R)
    (lh : Anchor.Local.LHInput K) : Prop :=
    PeriodFold.OwnGradedSide85.pairOutcome85
      (actualClosedGradedSide85 x) (actualClosedGradedSide85 y) (compare c d).iso ∧
    First.ActualOrbitSource85.allMarkingOutcome85
      (actualClosedOrbitSource85 x ra u₁) (actualClosedOrbitSource85 y rb u₂) J α δ ∧
    actualClosedOrbitOwnLHTernaryOutcome85 x ra u₁ J α lh ∧
    actualClosedOrbitOwnLHTernaryOutcome85 y rb u₂ J δ lh ∧
    IsEmpty (COS.Zigzag (actualClosedOrbitSource85 x ra u₁).Full
      (actualClosedOrbitSource85 y rb u₂).Full)

theorem originalHcDirectActualClosedSidesAllPackageMarkings85
    {F : Type u} [Field F] [Algebra (Base K) F]
    (inj : Function.Injective (algebraMap (Base K) F)) (roots : Block.RootCondition F)
    (cb : CB F) (euler : CBK F) (base : Block.RootCondition K)
    (ma : McKayClass K A) (mb : McKayClass K B)
    (cos : First.typedThreeEnvelope85 (actualClosedSideThree85 x ra u₁ base))
    (noFull : IsEmpty (COS.Zigzag (actualClosedOrbitSource85 x ra u₁).Full
      (actualClosedOrbitSource85 y rb u₂).Full))
    {R : Type u} [Ring R] [Algebra K R] (J : Pack K R)
    (α : (actualClosedOrbitSource85 x ra u₁).Ordinary ≃ₐ[K] R)
    (δ : (actualClosedOrbitSource85 y rb u₂).Ordinary ≃ₐ[K] R)
    (lh : Anchor.Local.LHInput K) :
    actualCor85WholePackageOutcome85 x y ra rb u₁ u₂ J α δ lh := by
  exact ⟨originalActualClosedSidesGradedPair85 x y ra rb inj roots cb euler base ma mb,
    First.ActualOrbitSource85.allMarkingsFromOwnNoFull85
      (actualClosedOrbitSource85 x ra u₁) (actualClosedOrbitSource85 y rb u₂)
      (actualClosedOrbitThreeInput85 x ra u₁ base) (actualClosedOrbitThreeInput85 y rb u₂ base)
      base (actualClosedOrbitThreeEnvelope85 x ra u₁ base cos) noFull J α δ,
    actualClosedOrbitOwnLHTernary85 x ra u₁ J α lh,
    actualClosedOrbitOwnLHTernary85 y rb u₂ J δ lh,noFull⟩

#print axioms originalHcDirectActualClosedSidesAllPackageMarkings85
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk
end
