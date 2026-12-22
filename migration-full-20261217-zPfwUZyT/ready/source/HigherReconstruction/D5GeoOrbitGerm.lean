import HigherReconstruction.D5GeoPointMarked
import HigherReconstruction.D5GeoOrbitSubmodule
import HigherReconstruction.D5GeoOrbitPoint
import HigherReconstruction.D5GeoPointEquation
/-! No additional threefold data are used to define the two coefficient
charts. The reduced algebra and its dual are obtained from stable End
on the actual support. No generator of the central torsion submodule
is supplied. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment
open CompletedQuotient
open CompletedGinzburg (finish finish_append composable_append)
open CompletedPathProduct (coeffs sumCuts sumCuts_only_first sumCuts_only_last)

namespace Disk
open GenericDoubleRoot Singular
variable {K : Type} [Field K]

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

open First ResidueDual.Node.Chart
attribute [local instance] First.four
set_option maxHeartbeats 5500000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 430000

theorem isDomain (c : K) [h : Fact (Height.Serre (Formal.S K))] :
    IsDomain (Local.BaseRing c) := domain c h.out

attribute [local instance] isDomain
variable [Fact (Height.Serre (Formal.S K))]

abbrev targetChart : Pack K T.Ordinary :=
  Standard.target K T.singularLocus.generator (target_residue (First.germ c).coords)

def zeroChart : Pack K (Quot (0 : K)) :=
  First.common T.W T.targetChart (T.α base)

abbrev dualAt (s : (balanced T.W).Choice) :=
  ResidueDual.Chart.Duality
    (Standard.source K T.singularLocus.generator (target_residue (First.germ c).coords)).chart
    (Standard.cech K T.singularLocus.generator (target_residue (First.germ c).coords))
    (ResidueDual.pull (actual K) (Kernel.actions s))

structure Cycle where
  comparison : (balanced T.W).Choice
  dual : T.dualAt comparison
  rep : (balanced T.W).Choice

namespace Cycle
variable {T S} (p : T.Cycle) (q : S.Cycle)
variable {R : Type} [Ring R] [Algebra K R] (D : Pack K R)
  (α : T.Ordinary ≃ₐ[K] R) (δ : S.Ordinary ≃ₐ[K] R)

def κ : First.Subs D :=
  First.line T.W T.targetChart (p.dual.relabel (actual K)) p.rep D α

theorem carrier :
    (p.κ D α : Set (FixedPhi.Ordinary.HH D.chart.actions 3)) =
      First.marked T.W T.targetChart (p.dual.relabel (actual K)) p.rep D α :=
  First.line_carrier T.W T.targetChart (p.dual.relabel (actual K)) p.rep D α

theorem rename (γ : T.Ordinary ≃ₐ[K] R) :
    First.move D (α.symm.trans γ) (p.κ D α) = p.κ D γ := by
  apply SetLike.coe_injective
  rw [First.move_carrier,p.carrier,p.carrier]
  exact First.renamed T.W T.targetChart (p.dual.relabel (actual K)) p.rep D α γ

end Cycle
end MarkedData

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
