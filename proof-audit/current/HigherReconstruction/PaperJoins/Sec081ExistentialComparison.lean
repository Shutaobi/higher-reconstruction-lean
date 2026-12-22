import HigherReconstruction.D5GeoChosenSeparation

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
theorem paperCounterexampleViaAlongSource21 {F : Type u} [Field F] [Algebra (Base K) F]
    (inj : Function.Injective (algebraMap (Base K) F)) (roots : Block.RootCondition F)
    (cb : CB F) (euler : CBK F) (base : Block.RootCondition K)
    (T : MarkedData c) (S : MarkedData d)
    (x : T.Path base L) (y : S.Path base L')
    (i : T.AR base) (j : T.LD base) (i' : S.AR base) (j' : S.LD base)
    (b : Booth A L) (b' : Booth A' L') (h : A.Connective) (h' : A'.Connective) :
    let U := T.showModel base x
    let V := S.showModel base y
    let f := T.duality base x i j
    let g := S.duality base y i' j'
    let m := Along.source b U.label
    let n := Along.source b' V.label
    ∃ (w : U.period.Target) (w' : V.period.Target)
      (γ : U.period.Target ≃ₐ[K] V.period.Target) (s : (Quot d)ˣ)
      (p : PeriodFold.Pair b b' U.period V.period U.label V.label (compare c d).iso),
      U.Chosen w ∧ V.Chosen w' ∧
      (∀ a, γ (U.source.i a) = V.source.i ((compare c d).iso a)) ∧
      (∀ z, γ z ∈ V.source.B ↔ z ∈ U.source.B) ∧
      (∀ a, V.source.i s * a = a * V.source.i s) ∧
      (∀ z ∈ U.source.B, γ z = V.source.i s * (from_dualities f g).ψ z) ∧
      (∀ (t : ℤ) v, V.period.π t (p.whole.g t v) = γ (U.period.π t v)) ∧
      (∀ v, n.label (p.base.g 0 v)=(compare c d).iso (m.label v)) ∧
      T.Agrees S base x y m n p ∧ Jets22.Detection c d := by
  exact HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk.counterexample
    inj roots cb euler base T S x y i j i' j' b b' h h'
    (Along.source b (T.showModel base x).label)
    (Along.source b' (S.showModel base y).label)
    ((T.showModel base x).over_source b)
    ((S.showModel base y).over_source b')

#print axioms paperCounterexampleViaAlongSource21
end Disk
end Moment
end HigherReconstruction.D5Contact.Formal.Geometry
end
