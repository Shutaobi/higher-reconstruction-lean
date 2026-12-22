import HigherReconstruction.DiagonalBRTVNativeShiftedRawConnectingRoofFunctorial31
import HigherReconstruction.DiagonalBRTVLiteralShiftedConnectingRoof31
import HigherReconstruction.DiagonalBRTVLiteralCokerSuccessiveShiftIso31

/-! The two original connecting maps agree with their first-derived
functorial shift, on the same normalized r+1 Coker labels. No inference
about a functor on the second quotient is made. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory
open FormalDiagonalHessian PointRecovery PointRecovery.Morita
open BoundedCoh SYStalk.StalkBounded
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (Q : Z2.Factor (P k I) F)

theorem actualLiteralOddShiftedConnectingRoof_eq_functorial31 [Fintype I] (a : Affine F) (r : ℤ) :
    actualLiteralOddShiftedConnectingRoof31 s Q a r =
      (nativeShiftDerivedObjIso31 r (object (s.literalShiftCokCoh31 Q))).inv ≫
        (nativeShiftDerivedFunctor31 R r).map (actualLiteralOddConnecting31 s Q a) ≫
          (actualLiteralOriginalCokerSuccessiveShiftIso31 s Q r).hom :=
  actualNativeShiftedRawConnectingRoof_postIso_eq_functorial31
    (actualLiteralOddStalkConeProjection31 s Q) (actualLiteralOddConnectingOut31 s Q)
    (actualLiteralOddConnecting31 s Q a) r
    (actualLiteralOddStalkConeProjection31_quasi31 s Q a) (actualLiteralOddConnecting_read31 s Q a)
    ((qAc R).mapIso (actualNativeStalkShiftOneThenIso31 (s.entryCok Q) r))

theorem actualLiteralEvenShiftedConnectingRoof_eq_functorial31 [Fintype I] (a : Affine F) (r : ℤ) :
    actualLiteralEvenShiftedConnectingRoof31 s Q a r =
      (nativeShiftDerivedObjIso31 r (object (s.entryCok Q))).inv ≫
        (nativeShiftDerivedFunctor31 R r).map (actualLiteralEvenConnecting31 s Q a) ≫
          (actualLiteralOddCokerSuccessiveShiftIso31 s Q r).hom :=
  actualNativeShiftedRawConnectingRoof_postIso_eq_functorial31
    (actualLiteralEvenStalkConeProjection31 s Q) (actualLiteralEvenConnectingOut31 s Q)
    (actualLiteralEvenConnecting31 s Q a) r
    (actualLiteralEvenStalkConeProjection31_quasi31 s Q a) (actualLiteralEvenConnecting_read31 s Q a)
    ((qAc R).mapIso (actualNativeStalkShiftOneThenIso31 (s.literalShiftCokCoh31 Q) r))

#print axioms actualLiteralOddShiftedConnectingRoof_eq_functorial31
#print axioms actualLiteralEvenShiftedConnectingRoof_eq_functorial31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
