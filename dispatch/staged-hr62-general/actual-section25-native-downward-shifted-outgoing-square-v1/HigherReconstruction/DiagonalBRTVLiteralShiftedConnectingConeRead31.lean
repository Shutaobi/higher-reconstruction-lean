import HigherReconstruction.DiagonalBRTVNativeStalkShiftedCokerLeg31
import HigherReconstruction.DiagonalBRTVLiteralShiftedConnectingRoof31

/-! Exact first-derived outgoing squares on the original normalized
odd and even Coker connecting maps, with the same r+1 stalk targets. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory
open FormalDiagonalHessian PointRecovery PointRecovery.Morita
open BoundedCoh
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (Q : Z2.Factor (P k I) F)

theorem actualLiteralOddShiftedConnectingCone_read31 [Fintype I] (a : Affine F) (r : ℤ) :
    (qAc R).map (actualNativeStalkShiftedCokerLeg31 (M:=s.entryCok Q) (actualLiteralOddStalkConeInclusion31 s Q)
      (actualLiteralOddStalkConeProjection31 s Q) r) ≫ actualLiteralOddShiftedConnectingRoof31 s Q a r =
      (qAc R).map (actualNativeChainConeSourceProjection31
        (actualNativeConeShiftMap31 (actualLiteralOddStalkConeInclusion31 s Q) r)) ≫
        (qAc R).map (actualNativeStalkConeShiftOutgoingTargetIso31 (s.entryCok Q) r).hom :=
  actualNativeStalkShiftedCokerLeg_read31 (M:=s.entryCok Q) (actualLiteralOddStalkConeInclusion31 s Q)
    (actualLiteralOddStalkConeProjection31 s Q) r (actualLiteralOddShiftedConnectingRoof31 s Q a r)
    (actualLiteralOddShiftedConnectingRoof_read31 s Q a r)

theorem actualLiteralEvenShiftedConnectingCone_read31 [Fintype I] (a : Affine F) (r : ℤ) :
    (qAc R).map (actualNativeStalkShiftedCokerLeg31 (M:=s.literalShiftCokCoh31 Q) (actualLiteralEvenStalkConeInclusion31 s Q)
      (actualLiteralEvenStalkConeProjection31 s Q) r) ≫ actualLiteralEvenShiftedConnectingRoof31 s Q a r =
      (qAc R).map (actualNativeChainConeSourceProjection31
        (actualNativeConeShiftMap31 (actualLiteralEvenStalkConeInclusion31 s Q) r)) ≫
        (qAc R).map (actualNativeStalkConeShiftOutgoingTargetIso31 (s.literalShiftCokCoh31 Q) r).hom :=
  actualNativeStalkShiftedCokerLeg_read31 (M:=s.literalShiftCokCoh31 Q) (actualLiteralEvenStalkConeInclusion31 s Q)
    (actualLiteralEvenStalkConeProjection31 s Q) r (actualLiteralEvenShiftedConnectingRoof31 s Q a r)
    (actualLiteralEvenShiftedConnectingRoof_read31 s Q a r)

#print axioms actualLiteralOddShiftedConnectingCone_read31
#print axioms actualLiteralEvenShiftedConnectingCone_read31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
