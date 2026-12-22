import HigherReconstruction.D5GeoPointSymbols

/-! The actual inverse label as a word in the supplied minimal model.

The lift of a single marked class is evaluated by the *given* unary
Taylor term; no change of basis is made in either the corner or the
minimal model. In particular its normalized cohomology label agrees with
the stable class recovered directly by clipping the chosen word. -/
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

def named : Quot (0:K) ≃ₗ[K] z.bare.model.zeroLetters :=
  (T.α base).symm.toLinearEquiv.trans
    (LinearEquiv.ofBijective _ (NCCR.Input.bijective T.W z.bare)).symm

theorem coordinate (a : Quot (0:K)) :
    z.bare.model.zeroCoordinates (z.named a) = (T.α base).symm a :=
  (LinearEquiv.ofBijective _ (NCCR.Input.bijective T.W z.bare)).apply_symm_apply _

theorem representative (a : Quot (0:K)) :
    T.W.i (z.liftOrdinary a) = NCCR.Input.representative T.W z.bare (z.named a) :=
  NCCR.Input.recovers T.W z.bare _

def classOf : Quot (0:K) ≃ₗ[K] COS.H T.Q 0 :=
  z.named.trans (NCCR.Input.unaryZero T.W z.bare)

theorem image (a : Quot (0:K)) :
    fullH0 T.W (z.classOf a) = (T.α base).symm a :=
  (NCCR.Input.marking T.W z.bare (z.named a)).trans (z.coordinate a)

theorem canon (a : Quot (0:K)) :
    T.read base (T.canon base) (z.classOf a) = z.stableRead a := by
  rw [T.read_canon,z.image,stableRead,← Standard.actual_inv K,z.lift_apply]

theorem vertex_class (i : V) :
    T.read base (T.canon base) (z.classOf (Disk.vertex (Weyl.diskArc (0:K)) i)) =
      T.s.vertex i := by
  rw [z.canon]
  exact z.stable i

theorem time_class :
    T.read base (T.canon base) (z.classOf ((φ c).iso (algebraMap (Base K) (Quot c) t))) =
      scalarAt c T.M t := by
  rw [z.canon,φ_on_time]
  exact z.time

#print axioms named
#print axioms coordinate
#print axioms representative
#print axioms classOf
#print axioms image
#print axioms canon
#print axioms vertex_class
#print axioms time_class
end Timed.BareSide
end MarkedData
end Disk
end Moment
end HigherReconstruction.D5Contact.Formal.Geometry
