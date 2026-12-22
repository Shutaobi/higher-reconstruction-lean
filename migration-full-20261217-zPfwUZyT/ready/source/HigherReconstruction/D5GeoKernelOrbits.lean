import HigherReconstruction.D5GeoKernelFull
import HigherReconstruction.D5GeoKernelEquiv

/-! The three equivalent readings of the orbit, including on bare
P₁ zigzags. Only the comparison with the full dg algebra requires
a bound on the simple Ext groups. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment
open CompletedQuotient
open CompletedGinzburg (finish finish_append composable_append)
open CompletedPathProduct (coeffs sumCuts sumCuts_only_first sumCuts_only_last)

namespace Disk
open GenericDoubleRoot Singular
universe u
variable {K : Type u} [Field K]

open Ordered Odd ResidueDual ResidueDual.Series
attribute [local instance] Ordered.scalars tower

open HigherReconstruction.HHPrimitive.COS HigherReconstruction.Periodic PeriodFold
set_option synthInstance.maxHeartbeats 50000
set_option maxHeartbeats 980000
attribute [local instance] Period.totalRing Period.totalAlg Period.totalModule
  Period.foldRing Period.foldAlg Period.foldModule

attribute [local instance] Transfer.disk_finite fibre Surface.ring Surface.alg Surface.uring Surface.ualg
variable {c d : K} {A A' L L' : AlgebraDG K}



open HHPrimitive Simples Transfer Fibre.MF

open FiniteQuotient Transfer.GeometryMap Transfer.GeometryMap.Reduction
attribute [local instance] Fibre.MF.scalars local_ring noeth
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 800000
set_option maxRecDepth 6500

variable [CharZero K]

attribute [local instance] MarkedData.addM MarkedData.baseM MarkedData.vecM MarkedData.scalars MarkedData.ambient
  MarkedData.compatible MarkedData.addA MarkedData.modA MarkedData.ring MarkedData.alg

attribute [local instance] Exhibit.sring Exhibit.tring Exhibit.salg Exhibit.talg
  Exhibit.ring Exhibit.alg
set_option maxHeartbeats 1600000

set_option maxHeartbeats 2400000


open PeifferBar PeifferBar.Adjoined
set_option maxRecDepth 12000
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 240000

namespace MarkedData
attribute [local instance] complete finiteM nonzeroM no_free Adjoined.neActual
  Corner.finite Series.isLocal Series.isNoetherian
open FiniteQuotient.Standard PeifferLinear PeifferBridge TwoTerm
variable (T : MarkedData c) (S : MarkedData d) (base : Block.RootCondition K)

set_option maxHeartbeats 5200000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 420000

namespace Side
variable {T S base} (a : T.Side base) (b : S.Side base)
    (cos : COS.HasEnvelope a.nccr.transfer.M a.nccr.transfer.m)
    {R : Type u} [Ring R] [Algebra K R] (D : Pack K R)
    (α : T.Ordinary ≃ₐ[K] R) (δ : S.Ordinary ≃ₐ[K] R)

def orbit := First.family D (a.line D α)

theorem orbit_eq (γ : T.Ordinary ≃ₐ[K] R) : a.orbit D α = a.orbit D γ :=
  (First.family_eq D).mpr ⟨_,a.rename D α γ⟩

theorem orbit_first :
    a.orbit D α = b.orbit D δ ↔ Nonempty (COS.Zigzag (window T.W) (window S.W)) :=
  First.orbit_first T.W S.W (T.markedPack base) (S.markedPack base)
    (a.coefficient T.sectionChoice) (b.coefficient S.sectionChoice)
    T.sectionChoice S.sectionChoice D α δ

include cos in
theorem orbit_path :
    a.orbit D α = b.orbit D δ ↔ Nonempty (COS.Zigzag T.Q S.Q) :=
  (First.family_eq D).trans ((a.unmarked_iff b cos D α δ).trans (First.unmarked_path T.W S.W))

end Side
end MarkedData

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
