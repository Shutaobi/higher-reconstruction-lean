import HigherReconstruction.D5GeoPointTags

/-!
# The same unary reader on arrows, t and all stable classes

The common identification is tangent on arrows. It does not keep t fixed:
the correction term occurs at the actual marked parameter of the LD chart.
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



namespace Timed.BareSide
variable {T S base} (z : BareSide T base) (w : BareSide S base)
local notation "R₀" => Local.BaseRing c

def stableRead (a : Quot (0:K)) : T.ordinary :=
  Ideal.Quotient.mk (freeIdeal R₀ T.M) (Standard.clip (z.liftOrdinary a))

theorem reassemble (a : Quot (0:K)) : T.common base (z.stableRead a) = a := by
  rw [stableRead,← Standard.actual_inv K]
  exact z.reads a

theorem transport (a : Quot (0:K)) :
    T.transport S base (z.stableRead a) = w.stableRead a := by
  change (S.common base).symm (T.common base (z.stableRead a)) = w.stableRead a
  rw [z.reassemble]
  apply (S.common base).injective
  rw [AlgEquiv.apply_symm_apply,w.reassemble]

theorem arrow (a : Edge) :
    z.stableRead ((φ c).iso (Disk.standard (Weyl.diskArc c) a)) = T.s.arrow a := by
  apply (T.common base).injective
  rw [z.reassemble]
  exact congrArg (φ c).iso ((T.chosen base).match_disk.2.1 a).symm

theorem time :
    z.stableRead (algebraMap (Base K) (Quot (0:K)) t -
      (PowerSeries.C c * Disk.half) • Disk.cycle (0:K)) = scalarAt c T.M t := by
  apply (T.common base).injective
  rw [z.reassemble,← φ_on_time]
  exact congrArg (φ c).iso ((T.chosen base).match_disk.2.2 t).symm

#print axioms stableRead
#print axioms reassemble
#print axioms transport
#print axioms arrow
#print axioms time
end Timed.BareSide
end MarkedData
end Disk
end Moment
end HigherReconstruction.D5Contact.Formal.Geometry
