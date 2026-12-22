import HigherReconstruction.D5GeoDiskFromSplit
import HigherReconstruction.D5GeoDiskRoot
import HigherReconstruction.D5GeoFoldCentre

/-!
Same graded algebra for the two specified inputs, with generic matrix,
rank and corner arguments now derived from the uniform external CB and
CBK statements. No matching of special-fibre generators is needed.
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
variable [CharZero K] {c d : K} {A A' L L' : AlgebraDG K}


open HHPrimitive Simples

theorem graded_of_cb {F : Type u} [Field F] [Algebra (Base K) F]
    (inj : Function.Injective (algebraMap (Base K) F)) (roots : Block.RootCondition F)
    (cb : CB F) (euler : CBK F) (base : Block.RootCondition K)
    (b : Booth A L) (b' : Booth A' L')
    (h : A.Connective) (h' : A'.Connective)
    (p : PeriodFold.Period L) (q : PeriodFold.Period L')
    (m : Mark L (Quot c)) (n : Mark L' (Quot d))
    {C : ResidueDual.Chart K (Red K (Quot c))} {D : ResidueDual.Chart K (Red K (Quot d))}
    (f : ResidueDual.Chart.Duality (build (separated c)) C (p.folded m).actions)
    (g : ResidueDual.Chart.Duality (build (separated d)) D (q.folded n).actions)
    (a : Surface (p.folded m)) (a' : Surface (q.folded n)) :
    Nonempty (PeriodFold.Pair b b' p q m n (compare c d).iso) := by
  obtain ⟨s⟩ := splitting_from_cb c inj roots cb euler
  obtain ⟨s'⟩ := splitting_from_cb d inj roots cb euler
  exact graded_of_split b b' h h' p q m n f g (Odd.squares base) (dual g).scalar s s' a a'

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
