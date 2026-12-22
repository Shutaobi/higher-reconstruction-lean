import HigherReconstruction.D5GeoKernelCycle
import HigherReconstruction.D5GeoKernelRepresentative
import HigherReconstruction.D5GeoKernelChart

/-! Representatives on both sides of the comparison. A signed
one-h-word cycle determines a closed matrix whose stable action is
the one in AR. Multiplication by the exact inverse-period cycle of
the §5 comparison returns the Booth class of the starting word. -/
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
variable {T S base} (a : T.Side base)

theorem readOdd_word (z : BarRead.Terms T.W) :
    (a.readOdd (BarRead.project T.W z)).val =
      (T.showModel base a.path).period.π (-1)
        (a.nccr.booth.xi.onH (-1) (Periodic.cls T.Q (-1) (BarRead.word T.W z))) :=
  let U := T.showModel base a.path
  BarRead.folded_word T.W a.input.booth U.period U.label z

theorem cycles_marked :
    Periodic.cls a.input.L (-2) a.nccr.period.x =
      a.path.equiv (-2) ((Roll.classesE K (T.chosen base).U.mf (i:=-2) rfl).q
        ((T.chosen base).U.mf.unity K)) ∧
    Periodic.cls a.input.L 2 a.nccr.period.y =
      a.path.equiv 2 ((Roll.classesE K (T.chosen base).U.mf (i:=2) rfl).q
        ((T.chosen base).U.mf.unity K)) :=
  ⟨(T.showModel base a.path).inverse_eq,(T.showModel base a.path).period_eq⟩

theorem word_to_matrix (s : (balanced T.W).Choice) (z : BarRead.Terms T.W) :
    let U := (T.chosen base).U
    ∃ w : U.mf.ZU K,
      (a.coefficient s).booth (BarRead.project T.W z) =
        Fibre.Through.descend (U.frame.oddAct U.frame.opposite w) ∧
      a.path.equiv 1 ((Roll.classesU K U.mf (i:=1) rfl).q w) =
        BarRead.raised T.W a.input.booth (T.showModel base a.path).period
          (T.showModel base a.path).label (BarRead.project T.W z) ∧
      PeriodFold.multiply (Periodic.cls a.input.L (-2) a.nccr.period.x)
        (a.path.equiv 1 ((Roll.classesU K U.mf (i:=1) rfl).q w)) rfl =
        a.nccr.booth.xi.onH (-1) (Periodic.cls T.Q (-1) (BarRead.word T.W z)) :=
  let b := T.chosen base
  BarRead.matrix_word (F:=b.U.mf) T.W a.input.booth (b.U.markedEven b.φ) a.path z
    (T.duality base a.path a.ar a.ld).booth
    (fun w => Fibre.Through.descend (b.U.frame.oddAct b.U.frame.opposite w))
    (b.U.duality_rep b.φ b.match_disk a.path T.p T.m b.θ b.j (T.cited base a.ar a.ld))

end Side
end MarkedData

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
