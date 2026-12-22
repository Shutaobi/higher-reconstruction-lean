import HigherReconstruction.DiagonalBRTVNativeShiftedRawConnectingRoof31
import HigherReconstruction.DiagonalBRTVNativeStalkSuccessiveShiftIso31
import HigherReconstruction.DiagonalBRTVLiteralOddConnecting31
import HigherReconstruction.DiagonalBRTVLiteralEvenConnecting31

/-! The exact shifted raw roofs on the same two Cokers, now with the
literal single-shift target r+1 using the stalk component cast. The
equations read the actual two given legs in qAc. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory
open FormalDiagonalHessian PointRecovery PointRecovery.Morita
open BoundedCoh SYStalk.StalkBounded
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (Q : Z2.Factor (P k I) F)

def actualLiteralOddShiftedConnectingRoof31 [Fintype I] (a : Affine F) (r : ℤ) :
    (qAc R).obj (nativeShift31 (object (s.literalShiftCokCoh31 Q)) r) ⟶
      (qAc R).obj (nativeShift31 (object (s.entryCok Q)) (r+1)) :=
  actualNativeShiftedRawConnectingRoof31
      (actualLiteralOddStalkConeProjection31 s Q) (actualLiteralOddConnectingOut31 s Q) r
      (actualLiteralOddStalkConeProjection31_quasi31 s Q a) ≫
    ((qAc R).mapIso (actualNativeStalkShiftOneThenIso31 (s.entryCok Q) r)).hom

def actualLiteralEvenShiftedConnectingRoof31 [Fintype I] (a : Affine F) (r : ℤ) :
    (qAc R).obj (nativeShift31 (object (s.entryCok Q)) r) ⟶
      (qAc R).obj (nativeShift31 (object (s.literalShiftCokCoh31 Q)) (r+1)) :=
  actualNativeShiftedRawConnectingRoof31
      (actualLiteralEvenStalkConeProjection31 s Q) (actualLiteralEvenConnectingOut31 s Q) r
      (actualLiteralEvenStalkConeProjection31_quasi31 s Q a) ≫
    ((qAc R).mapIso
      (actualNativeStalkShiftOneThenIso31 (s.literalShiftCokCoh31 Q) r)).hom

theorem actualLiteralOddShiftedConnectingRoof_read31 [Fintype I] (a : Affine F) (r : ℤ) :
    (qAc R).map ((nativeShiftBoundedFunctor31 R r).map
      (actualLiteralOddStalkConeProjection31 s Q)) ≫ actualLiteralOddShiftedConnectingRoof31 s Q a r =
      (qAc R).map ((nativeShiftBoundedFunctor31 R r).map (actualLiteralOddConnectingOut31 s Q)) ≫
        ((qAc R).mapIso (actualNativeStalkShiftOneThenIso31 (s.entryCok Q) r)).hom := by
  unfold actualLiteralOddShiftedConnectingRoof31
  rw [← CategoryTheory.Category.assoc, actualNativeShiftedRawConnectingRoof_read31]

theorem actualLiteralEvenShiftedConnectingRoof_read31 [Fintype I] (a : Affine F) (r : ℤ) :
    (qAc R).map ((nativeShiftBoundedFunctor31 R r).map
      (actualLiteralEvenStalkConeProjection31 s Q)) ≫ actualLiteralEvenShiftedConnectingRoof31 s Q a r =
      (qAc R).map ((nativeShiftBoundedFunctor31 R r).map (actualLiteralEvenConnectingOut31 s Q)) ≫
        ((qAc R).mapIso (actualNativeStalkShiftOneThenIso31 (s.literalShiftCokCoh31 Q) r)).hom := by
  unfold actualLiteralEvenShiftedConnectingRoof31
  rw [← CategoryTheory.Category.assoc, actualNativeShiftedRawConnectingRoof_read31]

#print axioms actualLiteralOddShiftedConnectingRoof31
#print axioms actualLiteralEvenShiftedConnectingRoof31
#print axioms actualLiteralOddShiftedConnectingRoof_read31
#print axioms actualLiteralEvenShiftedConnectingRoof_read31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
