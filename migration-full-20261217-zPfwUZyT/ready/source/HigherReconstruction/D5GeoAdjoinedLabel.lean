import HigherReconstruction.D5GeoAdjoinedMark
import HigherReconstruction.D5GeoChosenSeparation
import HigherReconstruction.PeifferStable
/-! §8, the fixed ordinary labels of the h-adjoined models.
No arbitrary H⁰ isomorphism replaces the stable-corner comparison. -/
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
variable (T : MarkedData c) (S : MarkedData d) (base : Block.RootCondition K)

abbrev W := (Standard.C (Local.BaseRing c) T.M).data K
abbrev Q := full T.W
abbrev Ordinary := (Standard.C (Local.BaseRing c) T.M).A K

def diskLabel : T.Ordinary ≃ₐ[K] Quot c :=
  (Standard.actual K).symm.trans (T.chosen base).φ

def α : T.Ordinary ≃ₐ[K] Quot (0 : K) :=
  (Standard.actual K).symm.trans (T.common base)

def canon := PeriodFold.adjoined T.W (T.diskLabel base)

theorem canon_eq (a : COS.H T.Q 0) :
    (T.canon base).label a =
      (T.chosen base).φ ((Standard.actual K).symm (fullH0 T.W a)) := rfl

theorem read_canon (a : COS.H T.Q 0) :
    T.read base (T.canon base) a = (Standard.actual K).symm (fullH0 T.W a) := by
  apply (T.chosen base).φ.injective
  rw [T.read_eq,T.canon_eq]

theorem between (a : T.Ordinary) :
    ((T.α base).trans (S.α base).symm) a =
      Standard.actual K (T.transport S base ((Standard.actual K).symm a)) := rfl

theorem zero_vertex (v : V) :
    T.α base (Standard.actual K (T.s.vertex v)) = Disk.vertex (Weyl.diskArc (0:K)) v := by
  change (φ c).iso ((T.chosen base).φ
    ((Standard.actual K).symm (Standard.actual K (T.s.vertex v)))) = _
  rw [AlgEquiv.symm_apply_apply,(T.chosen base).match_disk.1]
  exact (φ c).marked v

theorem canon_connective : T.Q.Connective := PeriodFold.connective T.W

end MarkedData

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
