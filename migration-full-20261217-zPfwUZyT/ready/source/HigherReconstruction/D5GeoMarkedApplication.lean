import HigherReconstruction.D5GeoMarkedSelect
import HigherReconstruction.D5GeoMarkedGraded

/-!
The R85 instantiation. No MF presentation, stable algebra isomorphism
on either fibre, marking of the surface algebra, or shift unit is input.
Both routes from the fixed ordinary marking are quantified explicitly.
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
attribute [local instance] Germ.addM Germ.baseM Germ.vecM Germ.scalars Germ.ambient
  Germ.compatible Germ.ring Germ.alg
attribute [local instance] Family.addM Family.baseM Family.vecM Family.scalars Family.ambient
  Family.compatible Family.addA Family.modA Family.ring Family.alg

theorem graded_families {F : Type u} [Field F] [Algebra (Base K) F]
    (inj : Function.Injective (algebraMap (Base K) F)) (roots : Block.RootCondition F)
    (cb : CB F) (euler : CBK F) (base : Block.RootCondition K)
    (b : Booth A L) (b' : Booth A' L') (h : A.Connective) (h' : A'.Connective)
    (T : Family c) (S : Family d) (x : T.Path L) (y : S.Path L')
    (m : Mark A (Quot c)) (n : Mark A' (Quot d))
    (o : (T.germ x).showModel.Over b m) (o' : (S.germ y).showModel.Over b' n)
    (f : T.chosen.U.input T.chosen.φ) (f' : S.chosen.U.input S.chosen.φ) :
    ∃ p : PeriodFold.Pair b b' (T.germ x).showModel.period (S.germ y).showModel.period
        (T.germ x).showModel.label (S.germ y).showModel.label (compare c d).iso,
      ∀ w, n.label (p.base.g 0 w)=(compare c d).iso (m.label w) :=
  graded_germs inj roots cb euler base b b' h h' (T.germ x) (S.germ y) m n o o' f f'


end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
