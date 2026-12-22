import HigherReconstruction.D5GeoPointTime
import HigherReconstruction.JQSection

/-!
# Bare transfer and the original geometry on the *same* ordinary algebra

No convention for naming source letters in a minimal model is supplied.
The unary term gives a unit-preserving linear section. On this section we
identify, in order, the stable idempotent, the marked disk vertex, and the
common ordinary label. Lifts to the endomorphism ring need not be idempotent.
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



namespace Timed

structure BareSide where
  bare : NCCR.Input T.W
  bcl : bclInput T.W
  L : AlgebraDG K
  booth : Booth T.Q L
  path : T.Path base L
  over : (T.showModel base path).Over booth (T.canon base)
  ar : T.AR base
  dual : T.TimeStacks base

namespace BareSide
variable {T S base} (z : BareSide T base)

def timed : T.Timed base where
  transfer := NCCR.Input.transfer T.W z.bare
  bcl := z.bcl
  L := z.L
  booth := z.booth
  path := z.path
  over := z.over
  ar := z.ar
  dual := z.dual

theorem unary (x : z.timed.transfer.M.zeroLetters) :
    z.timed.transfer.M.zeroCoordinates x = fullH0 T.W (NCCR.Input.unaryZero T.W z.bare x) :=
  NCCR.Input.read T.W z.bare x

local notation "R₀" => Local.BaseRing c

def liftOrdinary : Quot (0:K) →ₗ[K] Module.End R₀ (R₀ × T.M) :=
  (NCCR.Input.sectionMap T.W z.bare).comp (T.α base).symm.toLinearEquiv.toLinearMap

theorem lift_apply (a : Quot (0:K)) :
    (Standard.C R₀ T.M).read K (z.liftOrdinary a) = (T.α base).symm a :=
  NCCR.Input.split T.W z.bare _

theorem lift_one : z.liftOrdinary 1 = 1 := by
  change NCCR.Input.sectionMap T.W z.bare ((T.α base).symm 1) = 1
  rw [map_one,NCCR.Input.sectionUnit]

#print axioms timed
#print axioms unary
#print axioms liftOrdinary
#print axioms lift_apply
#print axioms lift_one
end BareSide
end Timed
end MarkedData
end Disk
end Moment
end HigherReconstruction.D5Contact.Formal.Geometry
