import HigherReconstruction.DiagonalBRTVActualSYPresentedStalkCoverViaSameCW9331
import HigherReconstruction.DiagonalBRTVActualSYEntryCokStableMapsViaNativeSecond31

/-! The exact same canonical Σ is an equivalence after the two
specified Buchweitz inputs on the actual native second quotient and the
named CW93 factorization on the original ιΘ. The theorem does not
instantiate these external inputs, nor infer a dg equivalence from H⁰. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
universe u
variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} [IsLocalRing R] (s : Fibre k R F) (a : Affine F)
set_option maxRecDepth 4500

theorem actualSYReferenceSigmaIsEquivalence_of_sameNativeClassical31
    (hCW : CW93PublishedFiniteStatement31 k R)
    (hObj : SecondDerivedPresentedStalkCover31 k s)
    (hMap : SecondDerivedEntryCokStableMaps31 k s) :
    (actualSYReferenceLiteralCokerFunctor31 k s a).IsEquivalence :=
  actualSYReferenceSigmaEquivOfStalksAndStableMaps31 k s a
    (actualSYPresentedStalkCover_of_publishedCW93_31 k s hCW hObj)
    (actualSYEntryCokStableMaps_of_sameNativeSecond31 k s hCW hMap)

#print axioms actualSYReferenceSigmaIsEquivalence_of_sameNativeClassical31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
