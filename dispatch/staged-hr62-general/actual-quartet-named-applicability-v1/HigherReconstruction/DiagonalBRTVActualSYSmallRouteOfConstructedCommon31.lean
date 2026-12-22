import HigherReconstruction.DiagonalBRTVNativeAllKoszulConstructedPerfect31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulPublishedPerfectOnly31
import HigherReconstruction.DiagonalBRTVActualSYLiteralSmallRouteViaFiniteQuartet31

/-! The small route uses the internal all-bounded K word model. Only the exact named perfect localization law of that chosen model remains. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh BoundedQuotient PointRecovery.Morita KoszulBounded31
open SYStalk.OmegaCup31
open TableHomLift31
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {F : P k I} (s : Fibre k R F)
variable (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F)
variable (Q₂ : ActualKoszulCohsSecondDrinfeldLiftModel31 s Q₁) (a : Affine F)
variable (h₁ : (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q₁).IsLocalization
  (actualKoszulCohsHZeroQuasi31 F))
variable (h₂ : (actualKoszulCohsSecondDrinfeldHZeroIngress31 s Q₁ Q₂).IsLocalization
  (actualKoszulCohsSecondDrinfeldNativeW31 s Q₁ a h₁))
variable (hK : NativeAllKoszulPublishedPerfectOnly31 s (nativeAllKoszulConstructedPerfect31 s))
variable (hCW : CW93PublishedFiniteStatement31 k R)
variable (d : ℕ) (hcard : Fintype.card I = d+1)
variable (hObj : SecondDerivedMCMStalkCover31 R d) (hOn : SecondDerivedEntryCokMapsOnto31 k s)
set_option maxRecDepth 4700


def actualSYCokerSmallRouteOfConstructedCommon31 :
    Route (ordinary F).model (actualSYReferenceSingularity31 k (R:=R)).model :=
  let Q := nativeAllKoszulConstructedPerfect31 s
  let hh := nativeAllKoszulPublishedVerdier_of_perfect31 s Q hK
  actualSYCokerSmallRouteViaFiniteQuartet31 s Q Q₁ Q₂ a h₁ h₂ hh hCW d hcard hObj hOn

#print axioms actualSYCokerSmallRouteOfConstructedCommon31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
