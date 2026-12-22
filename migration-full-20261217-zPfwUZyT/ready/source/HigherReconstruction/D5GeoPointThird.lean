import HigherReconstruction.D5GeoPointCited
import HigherReconstruction.D5GeoPointMarked
import HigherReconstruction.IDData

/-! The same marked family supplies the actual finite-projectivity
bound and the comparison on the five vertices. -/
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


structure External where
  i : PeriodFold.Cited T.W (Local.BaseRing c)
  path : T.Path base i.L
  over : (T.showModel base path).Over i.booth (T.canon base)
  ar : T.AR base
  ld : T.LD base

namespace External
variable {T S base} (e : T.External base)

def realize : T.Side base where
  input := e.i.attach (Local.BaseRing c) T.third
  path := e.path
  over := e.over
  ar := e.ar
  ld := e.ld

theorem exact_identity :
    e.realize.nccr.booth = e.i.booth ∧
    e.realize.nccr.period.x = (T.showModel base e.path).period.y ∧
    e.realize.nccr.period.y = (T.showModel base e.path).period.x ∧
    (∀ i, T.α base (Standard.actual K (T.s.vertex i)) =
      Disk.vertex (Weyl.diskArc (0:K)) i) :=
  ⟨rfl,rfl,rfl,(T.third_with_label base).2.2⟩

include e in
theorem regular_bound :
    ThreeBound (Local.BaseRing c) (Module.End (Local.BaseRing c)
      (Local.BaseRing c × T.M))ᵐᵒᵖ :=
  T.resolution e.realize.nccr

end External
end MarkedData

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
