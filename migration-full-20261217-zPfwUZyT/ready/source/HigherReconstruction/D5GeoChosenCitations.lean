import HigherReconstruction.D5GeoChosenPoint

/-!
The fixed marked comparison supplies both the maps in AR and
the ring of the local duality calculation. In particular IW 4.3
is discharged by the actual completed regular sequence here.
-/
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
namespace MarkedData
variable (T : MarkedData c) (base : Block.RootCondition K)
  (path : T.Path base L)

abbrev AR := (T.chosen base).U.arInput (T.chosen base).φ

abbrev LD := Model.dualityInput (T.chosen base).φ

def cited (i : T.AR base) (j : T.LD base) : (T.chosen base).U.input (T.chosen base).φ :=
  let b := T.chosen base
  b.U.fromRegularity b.φ b.match_disk T.regularity i j

def duality (i : T.AR base) (j : T.LD base) :
    ResidueDual.Chart.Duality (build (separated c)) (Model.support (T.chosen base).φ)
      (T.showModel base path).source.actions :=
  let b := T.chosen base
  b.U.duality b.φ b.match_disk path T.p T.m b.θ b.j (T.cited base i j)

theorem read_vertex (i : V) :
    (T.showModel base path).label.label (path.equiv 0
      ((Roll.classesE K (T.chosen base).U.mf (i:=0) rfl).q ((T.chosen base).z i))) =
    Disk.vertex (Weyl.diskArc c) i :=
  ((T.showModel base path).mark_eq ((T.chosen base).z i)).trans ((T.chosen base).disk i)

theorem fixed_reduction (i : V) :
    (T.showModel base path).rr.f (Disk.vertex (Weyl.diskArc c) i) =
      (T.showModel base path).D.E i :=
  (T.pinned base path).marks i

end MarkedData

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
