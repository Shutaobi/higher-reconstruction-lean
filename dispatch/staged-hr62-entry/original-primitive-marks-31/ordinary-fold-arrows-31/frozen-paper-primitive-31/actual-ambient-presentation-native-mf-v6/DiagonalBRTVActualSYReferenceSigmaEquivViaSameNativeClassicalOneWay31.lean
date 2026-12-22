import HigherReconstruction.DiagonalBRTVActualSYPresentedStalkCoverViaSameCW9331
import HigherReconstruction.DiagonalBRTVActualSYEntryCokStableMapsViaNativeSecondOneWay31
import HigherReconstruction.DiagonalBRTVActualSYReferenceLiteralCokerLinear31

/-! Return the actual canonical cokernel equivalence on the exact
original literal MF H⁰ source, assuming only the named, explicitly
listed ordinary inputs. Projective factor→zero was checked internally.
The result and the exposed forward map use the same Σ, not a replacement
functor or a dg lift of a merely ordinary equivalence. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
universe u
variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} [IsLocalRing R] (s : Fibre k R F) (a : Affine F)
set_option maxRecDepth 4500

theorem actualSYReferenceSigmaIsEquivalence_of_sameNativeClassicalOneWay31
    (hCW : CW93PublishedFiniteStatement31 k R) (hObj : SecondDerivedPresentedStalkCover31 k s)
    (hMap : SecondDerivedEntryCokStableMapsOneWay31 k s) :
    (actualSYReferenceLiteralCokerFunctor31 k s a).IsEquivalence :=
  actualSYReferenceSigmaEquivOfStalksAndStableMaps31 k s a
    (actualSYPresentedStalkCover_of_publishedCW93_31 k s hCW hObj)
    (actualSYEntryCokStableMaps_of_sameNativeSecondOneWay31 k s hCW hMap)

def actualSYLiteralCokerEquiv_of_sameNativeClassicalOneWay31
    (hCW : CW93PublishedFiniteStatement31 k R) (hObj : SecondDerivedPresentedStalkCover31 k s)
    (hMap : SecondDerivedEntryCokStableMapsOneWay31 k s) :
    Table.OriginalHZeroObj31 ((Z2.literal (algebraMap k (P k I)) F).dg) ≌
      Table.OriginalHZeroObj31 (actualSYReferenceSingularity31 k (R:=R)).model.dg :=
  actualSYLiteralCokerEquiv31 k s a
    (actualSYReferenceSigmaIsEquivalence_of_sameNativeClassicalOneWay31 k s a hCW hObj hMap)

theorem actualSYLiteralCokerEquiv_of_sameNativeClassicalOneWay_functor31
    (hCW : CW93PublishedFiniteStatement31 k R) (hObj : SecondDerivedPresentedStalkCover31 k s)
    (hMap : SecondDerivedEntryCokStableMapsOneWay31 k s) :
    (actualSYLiteralCokerEquiv_of_sameNativeClassicalOneWay31 k s a hCW hObj hMap).functor =
      actualSYReferenceLiteralCokerFunctor31 k s a := rfl

#print axioms actualSYReferenceSigmaIsEquivalence_of_sameNativeClassicalOneWay31
#print axioms actualSYLiteralCokerEquiv_of_sameNativeClassicalOneWay31
#print axioms actualSYLiteralCokerEquiv_of_sameNativeClassicalOneWay_functor31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
