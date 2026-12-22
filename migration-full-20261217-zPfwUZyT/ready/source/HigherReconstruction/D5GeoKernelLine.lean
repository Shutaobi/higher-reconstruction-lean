import HigherReconstruction.D5GeoKernelChoice
import HigherReconstruction.D5GeoKernelChart

/-! The actual submodule of normalized HH³ on a single algebra. It is
independent of all choices for fixed α, including the choice of the
duality comparison and both sections. -/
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
variable {T S base} (a : T.Side base) {R : Type u} [Ring R] [Algebra K R]
    (D : Pack K R) (α : T.Ordinary ≃ₐ[K] R)

def line : First.Subs D :=
  First.line T.W (T.markedPack base) (a.coefficient T.sectionChoice) T.sectionChoice D α

theorem initial :
    (a.line D α : Set (FixedPhi.Ordinary.HH D.chart.actions 3)) =
      (T.markedPack base).chart.phiStar D.chart α 3 ''
        (T.markedPack base).chart.canonicalCyclic
          ((a.coefficient T.sectionChoice).coefficients.cycle T.sectionChoice) :=
  First.line_carrier T.W (T.markedPack base) (a.coefficient T.sectionChoice)
    T.sectionChoice D α

theorem any_line (F : Pack K T.Ordinary) {C : ResidueDual.Chart K F.R}
    {s : (balanced T.W).Choice}
    (p : ResidueDual.Chart.Duality F.chart C (Kernel.actions s)) (r : (balanced T.W).Choice) :
    a.line D α = First.line T.W F p r D α :=
  First.unique_line T.W (T.markedPack base) (a.coefficient T.sectionChoice)
    T.sectionChoice D α F p r

theorem rename (γ : T.Ordinary ≃ₐ[K] R) :
    First.move D (α.symm.trans γ) (a.line D α) = a.line D γ := by
  apply SetLike.coe_injective
  rw [First.move_carrier,a.initial,a.initial]
  exact (T.markedPack base).chart.phiStar_rename D.chart α γ 3 _

abbrev chosenLine : First.Subs (diskPack (0 : K)) :=
  a.line (diskPack (0 : K)) (T.α base)

end Side
end MarkedData

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
