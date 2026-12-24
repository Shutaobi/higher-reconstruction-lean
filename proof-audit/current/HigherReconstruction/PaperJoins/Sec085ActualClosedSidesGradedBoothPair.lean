import HigherReconstruction.PaperJoins.Sec085ActualClosedSideWithoutLegacyMarkedData
import HigherReconstruction.D5GeoChosenGraded

/-! The actual graded Booth comparison on the same two chosen
closed geometric sides. The pair and its degree-zero read use exactly
these sides' periods, Booth arrows, and canonical labels. No minimal
fibre or ordinary Aut(A)-orbit input is needed. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk
open GenericDoubleRoot Singular Ordered Odd ResidueDual ResidueDual.Series
open HigherReconstruction.HHPrimitive HigherReconstruction.HHPrimitive.COS
open HigherReconstruction.Periodic PeriodFold
open HHPrimitive Simples Transfer Fibre.MF
open FiniteQuotient FiniteQuotient.Standard Transfer.GeometryMap Transfer.GeometryMap.Reduction
open PeifferBar PeifferBar.Adjoined PeifferLinear PeifferBridge TwoTerm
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
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 220000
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
variable (x : ActualClosedSide85 a p h) (y : ActualClosedSide85 a' p' h')
variable (ra : Result c M) (rb : Result d N)


include ra rb in
theorem originalActualClosedSidesGradedPair85
    {F : Type u} [Field F] [Algebra (Base K) F]
    (inj : Function.Injective (algebraMap (Base K) F)) (roots : Block.RootCondition F)
    (cb : CB F) (euler : CBK F) (base : Block.RootCondition K)
    (ma : McKayClass K A) (mb : McKayClass K B) :
    ∃ g : PeriodFold.Pair x.input.booth y.input.booth x.exhibit.period y.exhibit.period
          x.exhibit.label y.exhibit.label (compare c d).iso,
       ∀ v, (actualClosedCanon85 a').label (g.base.g 0 v) =
         (compare c d).iso ((actualClosedCanon85 a).label v) := by
  obtain ⟨_,_,_,_,g,_,_,_,_,_,_,_,read⟩ :=
    graded_pinned inj roots cb euler base x.exhibit y.exhibit
      (x.pinned ma base) (y.pinned mb base) (x.duality ra) (y.duality rb)
      x.input.booth y.input.booth (PeriodFold.connective ((Standard.C (Local.BaseRing c) M).data K))
      (PeriodFold.connective ((Standard.C (Local.BaseRing d) N).data K))
      (actualClosedCanon85 a) (actualClosedCanon85 a') x.over y.over
  exact ⟨g,read⟩

#print axioms originalActualClosedSidesGradedPair85
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk
end
