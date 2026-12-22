import HigherReconstruction.D5GeoPointMarked
import HigherReconstruction.D5GeoKernelDuality

/-! One choice of parameter for the entire family. The chart on
ordinary H⁰ only changes the label of the domain of q. The two copies
of the odd module are identified on actual representatives. -/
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

def diskPack (c : K) : Pack K (Quot c) where
  R := Red K (Quot c)
  chart := build (separated c)

def markedPack : Pack K T.Ordinary :=
  (diskPack c).relabel (T.diskLabel base).symm

theorem quotient_map (x : T.Ordinary) :
    (T.markedPack base).chart.q x = (diskPack c).chart.q (T.diskLabel base x) := rfl

def sectionChoice : (balanced T.W).Choice :=
  Classical.choice (balanced T.W).choices_exist

namespace Side
variable {T S base} (a : T.Side base)

theorem marked_booth (x : COS.H T.Q 0) :
    T.diskLabel base (fullH0 T.W x) =
      (T.showModel base a.path).label.label (a.nccr.booth.xi.onH 0 x) :=
  ((T.showModel base a.path).over_iff a.input.booth (T.canon base)).mp a.over x

def coefficient (s : (balanced T.W).Choice) :
    ResidueDual.Chart.Duality (T.markedPack base).chart
      (Model.support (T.chosen base).φ) (Kernel.actions s) :=
  let U := T.showModel base a.path
  BarRead.duality T.W a.input.booth U.period U.label (T.diskLabel base)
    s (T.duality base a.path a.ar a.ld) a.marked_booth

def readOdd :=
  let U := T.showModel base a.path
  BarRead.folded T.W a.input.booth U.period U.label

theorem coefficient_eq (s : (balanced T.W).Choice) (x : LinearMap.ker (balanced T.W).bd) :
    (a.coefficient s).omega x =
      (T.duality base a.path a.ar a.ld).omega (a.readOdd x) :=
  let U := T.showModel base a.path
  BarRead.omega T.W a.input.booth U.period U.label (T.diskLabel base)
    a.marked_booth s (T.duality base a.path a.ar a.ld) x

end Side
end MarkedData

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
