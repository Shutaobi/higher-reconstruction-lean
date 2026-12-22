import HigherReconstruction.D5GeoMarkedGraded
import HigherReconstruction.D5GeoIWMarked

/-! Graded comparison with the exact two AR inputs and local duality. -/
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
attribute [local instance] Germ.addM Germ.baseM Germ.vecM Germ.scalars Germ.ambient
  Germ.compatible Germ.ring Germ.alg


theorem graded_citations {F : Type u} [Field F] [Algebra (Base K) F]
    (inj : Function.Injective (algebraMap (Base K) F)) (roots : Block.RootCondition F)
    (cb : CB F) (euler : CBK F) (base : Block.RootCondition K)
    (b : Booth A L) (b' : Booth A' L') (h : A.Connective) (h' : A'.Connective)
    (U : Germ c L) (V : Germ d L')
    (m : Mark A (Quot c)) (n : Mark A' (Quot d)) (o : U.showModel.Over b m) (o' : V.showModel.Over b' n)
    (f : U.U.frame.FourThree) (f' : V.U.frame.FourThree)
    (i : U.U.arInput U.φ) (i' : V.U.arInput V.φ)
    (j : Model.dualityInput U.φ) (j' : Model.dualityInput V.φ) :
    ∃ p : PeriodFold.Pair b b' U.showModel.period V.showModel.period
        U.showModel.label V.showModel.label (compare c d).iso,
      ∀ x, n.label (p.base.g 0 x)=(compare c d).iso (m.label x) :=
  graded_germs inj roots cb euler base b b' h h' U V m n o o'
    (U.U.fromCitations U.φ U.fixed f i j) (V.U.fromCitations V.φ V.fixed f' i' j')

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
