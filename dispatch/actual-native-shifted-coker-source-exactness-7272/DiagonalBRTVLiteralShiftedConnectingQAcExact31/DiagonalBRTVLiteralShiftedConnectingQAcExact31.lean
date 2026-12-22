import HigherReconstruction.DiagonalBRTVNativeStalkShiftedCokerQAcExact31
import HigherReconstruction.DiagonalBRTVLiteralShiftedConnectingConeRead31

/-! Actual one-step downward lift for the odd and even normalized Coker
connecting maps. Each statement uses only the corresponding explicit
vanishing on the very same finite free middle, not a general Ext axiom or
a replacement endpoint. The vanishing itself is not supplied here. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory
open FormalDiagonalHessian PointRecovery PointRecovery.Morita
open BoundedCoh SYStalk.StalkBounded
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (Q : Z2.Factor (P k I) F)

theorem actualLiteralOddShiftedConnecting_postHits_of_middleHomSubsingleton31 [Fintype I]
    (a : Affine F) (M : Coh R) (r : ℤ)
    (hV : Subsingleton ((qAc R).obj (object M) ⟶
      (qAc R).obj (nativeShift31 (object (s.literalShiftFreeCoh31 Q)) (r+1)))) :
    Function.Surjective (fun b : (qAc R).obj (object M) ⟶
      (qAc R).obj (nativeShift31 (object (s.literalShiftCokCoh31 Q)) r) =>
        b ≫ actualLiteralOddShiftedConnectingRoof31 s Q a r) :=
  actualNativeStalkShiftedCoker_postHits_of_middleHomSubsingleton31 (M:=object M)
    (A:=s.entryCok Q) (B:=s.literalShiftFreeCoh31 Q)
    (actualLiteralOddStalkConeInclusion31 s Q) (actualLiteralOddStalkConeProjection31 s Q) r
    (actualLiteralOddShiftedConnectingRoof31 s Q a r)
    (actualLiteralOddShiftedConnectingCone_read31 s Q a r) hV

theorem actualLiteralEvenShiftedConnecting_postHits_of_middleHomSubsingleton31 [Fintype I]
    (a : Affine F) (M : Coh R) (r : ℤ)
    (hV : Subsingleton ((qAc R).obj (object M) ⟶
      (qAc R).obj (nativeShift31 (object (s.actualLiteralEvenFreeCoh31 Q)) (r+1)))) :
    Function.Surjective (fun b : (qAc R).obj (object M) ⟶
      (qAc R).obj (nativeShift31 (object (s.entryCok Q)) r) =>
        b ≫ actualLiteralEvenShiftedConnectingRoof31 s Q a r) :=
  actualNativeStalkShiftedCoker_postHits_of_middleHomSubsingleton31 (M:=object M)
    (A:=s.literalShiftCokCoh31 Q) (B:=s.actualLiteralEvenFreeCoh31 Q)
    (actualLiteralEvenStalkConeInclusion31 s Q) (actualLiteralEvenStalkConeProjection31 s Q) r
    (actualLiteralEvenShiftedConnectingRoof31 s Q a r)
    (actualLiteralEvenShiftedConnectingCone_read31 s Q a r) hV

#print axioms actualLiteralOddShiftedConnecting_postHits_of_middleHomSubsingleton31
#print axioms actualLiteralEvenShiftedConnecting_postHits_of_middleHomSubsingleton31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
