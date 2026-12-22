import HigherReconstruction.DiagonalBRTVNativeStalkSuccessiveShiftIso31
import HigherReconstruction.DiagonalBRTVNativePerfectIntegralShift31
import HigherReconstruction.DiagonalBRTVLiteralShiftCoh31

/-! The same two original Coker stalks after the first-derived shift.
Only their exact component object isomorphisms are read here. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory
open FormalDiagonalHessian PointRecovery PointRecovery.Morita
open BoundedCoh SYStalk.StalkBounded
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (Q : Z2.Factor (P k I) F)

def actualLiteralOriginalCokerSuccessiveShiftIso31 (r : ℤ) :
    (nativeShiftDerivedFunctor31 R r).obj
        ((qAc R).obj (nativeShift31 (object (s.entryCok Q)) 1)) ≅
      (qAc R).obj (nativeShift31 (object (s.entryCok Q)) (r+1)) :=
  nativeShiftDerivedObjIso31 r (nativeShift31 (object (s.entryCok Q)) 1) ≪≫
    (qAc R).mapIso (actualNativeStalkShiftOneThenIso31 (s.entryCok Q) r)

def actualLiteralOddCokerSuccessiveShiftIso31 (r : ℤ) :
    (nativeShiftDerivedFunctor31 R r).obj
        ((qAc R).obj (nativeShift31 (object (s.literalShiftCokCoh31 Q)) 1)) ≅
      (qAc R).obj (nativeShift31 (object (s.literalShiftCokCoh31 Q)) (r+1)) :=
  nativeShiftDerivedObjIso31 r (nativeShift31 (object (s.literalShiftCokCoh31 Q)) 1) ≪≫
    (qAc R).mapIso (actualNativeStalkShiftOneThenIso31 (s.literalShiftCokCoh31 Q) r)

#print axioms actualLiteralOriginalCokerSuccessiveShiftIso31
#print axioms actualLiteralOddCokerSuccessiveShiftIso31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
