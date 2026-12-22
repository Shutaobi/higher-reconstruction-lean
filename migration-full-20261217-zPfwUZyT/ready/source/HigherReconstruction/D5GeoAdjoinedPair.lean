import HigherReconstruction.D5GeoAdjoinedLabel
/-! The same chosen graded comparison on the literal h-adjoined models.
The maps α to the fixed A₀ are the ones to use in the orbit criterion. -/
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

theorem match_zero (a : Quot c) :
    (φ d).iso ((compare c d).iso a) = (φ c).iso a := by
  change (φ d).iso ((φ d).iso.symm ((φ c).iso a)) = (φ c).iso a
  rw [AlgEquiv.apply_symm_apply]

theorem cohere (a : COS.H T.Q 0) (z : COS.H S.Q 0)
    (e : (S.canon base).label z = (compare c d).iso ((T.canon base).label a)) :
    S.α base (fullH0 S.W z) = T.α base (fullH0 T.W a) := by
  change (φ d).iso ((S.canon base).label z) = (φ c).iso ((T.canon base).label a)
  exact (congrArg (φ d).iso e).trans (match_zero (d:=d) ((T.canon base).label a))

/-- One comparison on the two actual Q's, including the chosen
factorization-level lift data. -/
theorem paired {F : Type u} [Field F] [Algebra (Base K) F]
    (inj : Function.Injective (algebraMap (Base K) F)) (roots : Block.RootCondition F)
    (cb : CB F) (euler : CBK F)
    (x : T.Path base L) (y : S.Path base L')
    (i : T.AR base) (j : T.LD base) (i' : S.AR base) (j' : S.LD base)
    (b : Booth T.Q L) (b' : Booth S.Q L')
    (o : (T.showModel base x).Over b (T.canon base))
    (o' : (S.showModel base y).Over b' (S.canon base)) :
    let U := T.showModel base x
    let V := S.showModel base y
    let f := T.duality base x i j
    let g := S.duality base y i' j'
    ∃ (w : U.period.Target) (w' : V.period.Target)
      (γ : U.period.Target ≃ₐ[K] V.period.Target) (s : (Quot d)ˣ)
      (p : PeriodFold.Pair b b' U.period V.period U.label V.label (compare c d).iso),
      U.Chosen w ∧ V.Chosen w' ∧
      (∀ a, γ (U.source.i a) = V.source.i ((compare c d).iso a)) ∧
      (∀ z, γ z ∈ V.source.B ↔ z ∈ U.source.B) ∧
      (∀ a, V.source.i s * a = a * V.source.i s) ∧
      (∀ z ∈ U.source.B, γ z = V.source.i s * (from_dualities f g).ψ z) ∧
      (∀ (t : ℤ) v, V.period.π t (p.whole.g t v) = γ (U.period.π t v)) ∧
      (∀ v, S.α base (fullH0 S.W (p.base.g 0 v)) = T.α base (fullH0 T.W v)) ∧
      T.Agrees S base x y (T.canon base) (S.canon base) p ∧ Jets22.Detection c d := by
  obtain ⟨w,w',γ,s,p,hw,hw',even,odd,central,correct,square,label,agrees,detect⟩ :=
    counterexample inj roots cb euler base T S x y i j i' j' b b' T.canon_connective
      S.canon_connective (T.canon base) (S.canon base) o o'
  exact ⟨w,w',γ,s,p,hw,hw',even,odd,central,correct,square,
    fun v => T.cohere S base v _ (label v),agrees,detect⟩

end MarkedData

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
