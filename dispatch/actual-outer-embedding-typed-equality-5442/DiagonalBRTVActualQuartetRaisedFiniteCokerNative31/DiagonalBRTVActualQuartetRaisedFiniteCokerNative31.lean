import HigherReconstruction.DiagonalBRTVActualQuartetSmallRaisedCokerHZero31
import HigherReconstruction.DiagonalBRTVActualQuartetFiniteRaisedOuterVerticalExact31
import HigherReconstruction.DiagonalBRTVActualQuartetFiniteRaisedInnerVerticalIso31
import HigherReconstruction.DiagonalBRTVQuartetRouteCokerVerticalSameEnds31

/-! Paste the actual four exact H⁰ squares, preserving the ordinary functors of the two original routes. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh BoundedQuotient PointRecovery.Morita KoszulBounded31
open SYStalk.OmegaCup31
open TableHomLift31
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {F : P k I} (s : Fibre k R F) (Q : NativeAllKoszulPerfectFree31 s)
variable (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F)
variable (Q₂ : ActualKoszulCohsSecondDrinfeldLiftModel31 s Q₁) (a : Affine F)
variable (h₁ : (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q₁).IsLocalization
  (actualKoszulCohsHZeroQuasi31 F))
variable (h₂ : (actualKoszulCohsSecondDrinfeldHZeroIngress31 s Q₁ Q₂).IsLocalization
  (actualKoszulCohsSecondDrinfeldNativeW31 s Q₁ a h₁))
variable (hK : NativeAllKoszulPublishedVerdier31 s Q) (hCW : CW93PublishedFiniteStatement31 k R)
variable (d : ℕ) (hcard : Fintype.card I = d+1)
variable (hObj : SecondDerivedMCMStalkCover31 R d) (hOn : SecondDerivedEntryCokMapsOnto31 k s)
set_option maxRecDepth 4700


def actualQuartetRaisedSmallVsLargeCokerHZero31 :=
  quartetRouteCokerVerticalSameEnds31
    (actualQuartetFiniteRaisedCWQE31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn)
    (actualQuartetFiniteRaisedWordQE31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn)
    (actualQuartetFiniteRaisedProjectiveQE31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn)
    (actualQuartetFiniteRaisedFoldQE31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn)
    (nativeWordCWQuasiEquiv31 k s hCW)
    (nativeWordAllKoszulLeftQuasiEquiv31 s Q a hK)
    (nativeAllKoszulSecondRightQuasiEquiv31 s Q Q₁ Q₂ a h₁ h₂ hK)
    (actualKoszulCohsSecondDrinfeldFoldQuasiEquiv_of_directCoker31 s Q₁ Q₂ a h₁ h₂ hCW d hcard hObj hOn)
    (actualQuartetFiniteWordVerticalQE31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn)
    (actualQuartetFiniteCommonVerticalQE31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn)
    (actualQuartetFiniteProjectiveVerticalQE31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn)
    (actualQuartetFiniteRaisedCWVerticalExact31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn)
    (actualQuartetFiniteRaisedWordVerticalIso31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn)
    (actualQuartetFiniteRaisedProjectiveVerticalIso31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn)
    (actualQuartetFiniteRaisedFoldVerticalExact31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn)

#print axioms actualQuartetRaisedSmallVsLargeCokerHZero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
