import HigherReconstruction.D5GeoPointPeriod
import HigherReconstruction.D5GeoPointGerm
/-! Glue the §5 algebraic inputs to the exact period and marking of
the §8 comparison. No second period unit or second Booth arrow is
asked for: even the two cycle representatives are fixed. -/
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

structure Side where
  input : BeforePeriod T.W (Local.BaseRing c)
  path : T.Path base input.L
  over : (T.showModel base path).Over input.booth (T.canon base)
  ar : T.AR base
  ld : T.LD base

namespace Side
variable {T S base} (a : T.Side base) (b : S.Side base)

abbrev nccr : T.algebraic := a.input.insert (T.showModel base a.path).period

theorem period_cycles :
    a.nccr.period.x = (T.showModel base a.path).period.y ∧
    a.nccr.period.y = (T.showModel base a.path).period.x :=
  ⟨a.input.chosen_inverse _,a.input.chosen_positive _⟩

def Same : Prop :=
  let U := T.showModel base a.path
  let V := S.showModel base b.path
  let f := T.duality base a.path a.ar a.ld
  let g := S.duality base b.path b.ar b.ld
  ∃ (w : U.period.Target) (w' : V.period.Target)
    (γ : U.period.Target ≃ₐ[K] V.period.Target) (s : (Quot d)ˣ)
    (p : PeriodFold.Pair a.nccr.booth b.nccr.booth U.period V.period U.label V.label (compare c d).iso),
    U.Chosen w ∧ V.Chosen w' ∧
    (∀ i, γ (U.source.i i) = V.source.i ((compare c d).iso i)) ∧
    (∀ z, γ z ∈ V.source.B ↔ z ∈ U.source.B) ∧
    (∀ t, V.source.i s * t = t * V.source.i s) ∧
    (∀ z ∈ U.source.B, γ z = V.source.i s * (from_dualities f g).ψ z) ∧
    (∀ (t : ℤ) v, V.period.π t (p.whole.g t v) = γ (U.period.π t v)) ∧
    (∀ v, S.α base (fullH0 S.W (p.base.g 0 v)) = T.α base (fullH0 T.W v)) ∧
    T.Agrees S base a.path b.path (T.canon base) (S.canon base) p ∧ Jets22.Detection c d

theorem same {F : Type u} [Field F] [Algebra (Base K) F]
    (inj : Function.Injective (algebraMap (Base K) F)) (roots : Block.RootCondition F)
    (cb : CB F) (euler : CBK F) : a.Same b :=
  T.paired S base inj roots cb euler a.path b.path a.ar a.ld b.ar b.ld
    a.input.booth b.input.booth a.over b.over

end Side
end MarkedData

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
