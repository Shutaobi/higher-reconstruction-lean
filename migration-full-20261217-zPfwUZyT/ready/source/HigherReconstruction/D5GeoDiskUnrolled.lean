import HigherReconstruction.D5GeoExhibitMark

/-!
§8.3 in the literal models. The markings on H⁰(Q) can be fixed in
advance. The two crossed levels in the square have different data:
the named Booth arrow versus transport through an arbitrary dg zigzag.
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
attribute [local instance] Exhibit.sring Exhibit.tring Exhibit.salg Exhibit.talg
  Exhibit.ring Exhibit.alg

variable [CharZero K]

theorem graded_unrolled {F : Type u} [Field F] [Algebra (Base K) F]
    (inj : Function.Injective (algebraMap (Base K) F)) (roots : Block.RootCondition F)
    (cb : CB F) (euler : CBK F) (base : Block.RootCondition K)
    (b : Booth A L) (b' : Booth A' L') (h : A.Connective) (h' : A'.Connective)
    (U : Exhibit c L) (V : Exhibit d L')
    (m : Mark A (Quot c)) (n : Mark A' (Quot d)) (o : U.Over b m) (o' : V.Over b' n)
    {C : ResidueDual.Chart K (Red K (Quot c))} {D : ResidueDual.Chart K (Red K (Quot d))}
    (f : ResidueDual.Chart.Duality (build (separated c)) C (U.period.folded U.label).actions)
    (g : ResidueDual.Chart.Duality (build (separated d)) D (V.period.folded V.label).actions) :
    ∃ p : PeriodFold.Pair b b' U.period V.period U.label V.label (compare c d).iso,
      ∀ x, n.label (p.base.g 0 x)=(compare c d).iso (m.label x) := by
  obtain ⟨p⟩ := graded_of_mf inj roots cb euler base b b' h h' U.period V.period U.label V.label
    f g U.raw V.raw
  exact ⟨p,U.specified b m V b' n o o' p⟩


end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
