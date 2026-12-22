import HigherReconstruction.D5GeoChosenOrdinary
import HigherReconstruction.D5GeoChosenPeriod
/-! Identification of the *same* graded isomorphism at H⁰ with the
geometric stable-endomorphism equivalence, on the five labels and on
the chosen degree -2 period. -/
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
  (x : T.Path base L) (y : S.Path base L')
  {b : Booth A L} {b' : Booth A' L'} (m : Mark A (Quot c)) (n : Mark A' (Quot d))

/-- Conditions on the actual graded comparison, before forgetting
the geometric identifications or the periodic arrows. -/
structure Agrees (p : PeriodFold.Pair b b' (T.showModel base x).period (S.showModel base y).period
    (T.showModel base x).label (S.showModel base y).label (compare c d).iso) : Prop where
  stable : ∀ a, S.read base n (p.base.g 0 a) = T.transport S base (T.read base m a)
  labels : ∀ i, p.base.g 0 ((T.read base m).symm (T.s.vertex i)) =
    (S.read base n).symm (S.s.vertex i)
  time : ∀ h : ℕ, p.base.g 0 ((T.read base m).symm (scalarAt c T.M t ^ (3+h))) =
    (S.read base n).symm (scalarAt d S.M t ^ (3+h))
  period : p.base.g (-2) (pullPeriod b (T.showModel base x).period) =
    pullPeriod b' (S.showModel base y).period
  odd : ∀ a b : COS.H A (-1), p.base.g (-2) (PeriodFold.multiply (L:=A) a b rfl) =
    PeriodFold.multiply (L:=A') (p.base.g (-1) a) (p.base.g (-1) b) rfl

theorem agrees
    (p : PeriodFold.Pair b b' (T.showModel base x).period (S.showModel base y).period
      (T.showModel base x).label (S.showModel base y).label (compare c d).iso)
    (eq : ∀ a, n.label (p.base.g 0 a) = (compare c d).iso (m.label a)) :
    T.Agrees S base x y m n p := by
  have h (a : COS.H A 0) :
      S.read base n (p.base.g 0 a) = T.transport S base (T.read base m a) := by
    apply (S.chosen base).φ.injective
    rw [S.read_eq,T.transport_eq,T.read_eq,eq]
  refine ⟨h,?_,?_,p.chosen,fun a b => p.base.mul a b rfl⟩
  · intro i
    apply (S.read base n).injective
    rw [h,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,T.transport_vertex]
  · intro j
    apply (S.read base n).injective
    rw [h,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,T.transport_powers]

end MarkedData

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
