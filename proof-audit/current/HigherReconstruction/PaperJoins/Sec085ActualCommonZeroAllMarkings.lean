import HigherReconstruction.PaperJoins.Sec085ActualWholePackageCor85
import HigherReconstruction.PaperJoins.Sec085ActualOrbitCanonicalMarkToZero

/-! The printed Corollary 8.5 comparison on the one canonical ordinary
Quot(0), with all ordinary markings quantified in the result. The
native full-path exclusion is stated on the actual typed Full aliases,
and is passed along the two literal package Full reads. No arbitrary
common algebra or chosen common marking is an input. -/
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


theorem originalActualClosedSidesCommonZeroAllMarkings85
    {F : Type u} [Field F] [Algebra (Base K) F]
    (inj : Function.Injective (algebraMap (Base K) F)) (roots : Block.RootCondition F)
    (cb : CB F) (euler : CBK F) (base : Block.RootCondition K)
    (ma : McKayClass K A) (mb : McKayClass K B)
    (cos : First.typedThreeEnvelope85 (actualClosedSideThree85 x ra u₁ base))
    (none : IsEmpty (COS.Zigzag
      (actualClosedFull85 (K:=K) (c:=c) (M:=M))
      (actualClosedFull85 (K:=K) (c:=d) (M:=N))))
    (lh : Anchor.Local.LHInput K) :
    actualCor85WholePackageOutcome85 x y ra rb u₁ u₂
      (actualCommonZeroDiskPack85 (K:=K))
      (actualClosedOrbitCanonicalMarkToZero85 x ra u₁)
      (actualClosedOrbitCanonicalMarkToZero85 y rb u₂) lh := by
  have noFull : IsEmpty (COS.Zigzag (actualClosedOrbitSource85 x ra u₁).Full
      (actualClosedOrbitSource85 y rb u₂).Full) := by
    rw [actualClosedOrbitSourceFull85 x ra u₁,actualClosedOrbitSourceFull85 y rb u₂]
    exact none
  exact originalHcDirectActualClosedSidesAllPackageMarkings85 x y ra rb u₁ u₂
    inj roots cb euler base ma mb cos noFull (actualCommonZeroDiskPack85 (K:=K))
    (actualClosedOrbitCanonicalMarkToZero85 x ra u₁)
    (actualClosedOrbitCanonicalMarkToZero85 y rb u₂) lh

#print axioms originalActualClosedSidesCommonZeroAllMarkings85
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk
end
