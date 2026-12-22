import HigherReconstruction.D5GeoPointPowers
import HigherReconstruction.D5GeoAdjoinedLabel

/-! The named ordinary comparison preserves t precisely on the diagonal.
All powers starting at 3 are transported nevertheless. This is a statement
about the one constructed comparison, not arbitrary linear identifications. -/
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



namespace MarkedData
variable (T : MarkedData c) (S : MarkedData d) (base : Block.RootCondition K)

theorem transport_time_iff :
    T.transport S base (scalarAt c T.M t) = scalarAt d S.M t ↔ c = d := by
  rw [← (S.chosen base).φ.injective.eq_iff,T.transport_eq,
    (T.chosen base).match_disk.2.2,(S.chosen base).match_disk.2.2]
  exact marked_time_iff c d

/-- In particular this is *the same* H⁰ comparison, with the canonical
corner identifications on the two sides, as in the Peiffer orbit. -/
theorem α_time_iff :
    ((T.α base).trans (S.α base).symm) (Standard.actual K (scalarAt c T.M t)) =
      Standard.actual K (scalarAt d S.M t) ↔ c = d := by
  rw [T.between S base,AlgEquiv.symm_apply_apply,
    (Standard.actual (T:=Local.BaseRing d) (M:=S.M) K).injective.eq_iff]
  exact T.transport_time_iff S base

theorem α_power_iff (n : ℕ) :
    ((T.α base).trans (S.α base).symm) (Standard.actual K ((scalarAt c T.M t)^n)) =
      Standard.actual K ((scalarAt d S.M t)^n) ↔ c = d ∨ n = 0 ∨ 3 ≤ n := by
  rw [T.between S base,AlgEquiv.symm_apply_apply,
    (Standard.actual (T:=Local.BaseRing d) (M:=S.M) K).injective.eq_iff,
    ← (S.chosen base).φ.injective.eq_iff,T.transport_eq,map_pow (T.chosen base).φ,
    map_pow (S.chosen base).φ,(T.chosen base).match_disk.2.2,(S.chosen base).match_disk.2.2]
  exact marked_power_iff c d n

theorem genuinely_unmarked (h : c ≠ d) :
    (∀ i, T.transport S base (T.s.vertex i) = S.s.vertex i) ∧
    T.transport S base (scalarAt c T.M t) ≠ scalarAt d S.M t ∧
    (∀ n : ℕ, T.transport S base ((scalarAt c T.M t)^(3+n)) = (scalarAt d S.M t)^(3+n)) :=
  ⟨T.transport_vertex S base,(T.transport_time_iff S base).not.mpr h,T.transport_powers S base⟩

#print axioms transport_time_iff
#print axioms α_time_iff
#print axioms α_power_iff
#print axioms genuinely_unmarked
end MarkedData
end Disk
end Moment
end HigherReconstruction.D5Contact.Formal.Geometry
