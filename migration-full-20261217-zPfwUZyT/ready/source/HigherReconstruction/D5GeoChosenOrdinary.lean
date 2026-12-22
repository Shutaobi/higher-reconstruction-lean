import HigherReconstruction.D5GeoChosenGraded
/-! The ordinary equivalence is on the chosen stable endomorphism rings.
Its source and target identifications are those used to construct the
same two marked matrix-factorization comparisons. -/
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

abbrev ordinary := Stable (Local.BaseRing c) T.M

def common : T.ordinary ≃ₐ[K] Quot (0 : K) := (T.chosen base).φ.trans (φ c).iso

def transport : T.ordinary ≃ₐ[K] S.ordinary :=
  (T.common base).trans (S.common base).symm

theorem transport_eq (a : T.ordinary) :
    (S.chosen base).φ (T.transport S base a) = (compare c d).iso ((T.chosen base).φ a) := by
  change (S.chosen base).φ ((S.chosen base).φ.symm ((compare c d).iso ((T.chosen base).φ a))) = _
  rw [AlgEquiv.apply_symm_apply]

theorem transport_vertex (i : V) :
    T.transport S base (T.s.vertex i) = S.s.vertex i := by
  apply (S.chosen base).φ.injective
  rw [T.transport_eq,(T.chosen base).match_disk.1,(S.chosen base).match_disk.1,(compare c d).marked]

/-- The construction fixes t³ (and higher powers), with no claim for t. -/
theorem transport_powers (n : ℕ) :
    T.transport S base ((scalarAt c T.M t)^(3+n)) = (scalarAt d S.M t)^(3+n) := by
  apply (S.chosen base).φ.injective
  rw [T.transport_eq,map_pow (T.chosen base).φ,map_pow (S.chosen base).φ,
    (T.chosen base).match_disk.2.2,(S.chosen base).match_disk.2.2,compare_power]

theorem transport_trans {k : K} (U : MarkedData k) (a : T.ordinary) :
    S.transport U base (T.transport S base a) = T.transport U base a := by
  apply (U.chosen base).φ.injective
  rw [S.transport_eq,T.transport_eq,T.transport_eq,comparison_coherent]

def read (m : Mark A (Quot c)) : COS.H A 0 ≃ₗ[K] T.ordinary :=
  m.label.trans (T.chosen base).φ.symm.toLinearEquiv

theorem read_eq (m : Mark A (Quot c)) (a : COS.H A 0) :
    (T.chosen base).φ (T.read base m a) = m.label a :=
  (T.chosen base).φ.apply_symm_apply _

theorem read_label (m : Mark A (Quot c)) (i : V) :
    T.read base m (m.label.symm (Disk.vertex (Weyl.diskArc c) i)) = T.s.vertex i := by
  apply (T.chosen base).φ.injective
  rw [T.read_eq,LinearEquiv.apply_symm_apply,(T.chosen base).match_disk.1]

end MarkedData

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
