import HigherReconstruction.D5GeoPointUnary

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



namespace Timed
namespace BareSide
variable {T S base} (z : BareSide T base)
local notation "R₀" => Local.BaseRing c

theorem reads (a : Quot (0:K)) :
    T.α base ((Standard.C R₀ T.M).read K (z.liftOrdinary a)) = a := by
  rw [z.lift_apply,AlgEquiv.apply_symm_apply]

local notation "v₀" => Disk.vertex (Weyl.diskArc (0:K))

theorem vertex (i : V) :
    (Standard.C R₀ T.M).read K (z.liftOrdinary (v₀ i)) = Standard.actual K (T.s.vertex i) :=
  (T.α base).injective ((z.reads _).trans (T.zero_vertex base i).symm)

theorem stable (i : V) :
    Ideal.Quotient.mk (freeIdeal R₀ T.M) (Standard.clip (z.liftOrdinary (v₀ i))) =
      T.s.vertex i := by
  rw [← Standard.actual_inv K]
  change (Standard.actual K).symm ((Standard.C R₀ T.M).read K (z.liftOrdinary (v₀ i))) = _
  rw [z.vertex,AlgEquiv.symm_apply_apply]

theorem disk (i : V) :
    T.diskLabel base ((Standard.C R₀ T.M).read K (z.liftOrdinary (v₀ i))) =
      Disk.vertex (Weyl.diskArc c) i := by
  rw [z.vertex]
  change (T.chosen base).φ ((Standard.actual K).symm (Standard.actual K (T.s.vertex i))) = _
  rw [AlgEquiv.symm_apply_apply,(T.chosen base).match_disk.1]

#print axioms reads
#print axioms vertex
#print axioms stable
#print axioms disk
end BareSide
end Timed
end MarkedData
end Disk
end Moment
end HigherReconstruction.D5Contact.Formal.Geometry
