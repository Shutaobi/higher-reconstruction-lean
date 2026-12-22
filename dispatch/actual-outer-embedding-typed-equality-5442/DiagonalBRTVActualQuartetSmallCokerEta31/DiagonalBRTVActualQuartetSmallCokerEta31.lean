import HigherReconstruction.DiagonalBRTVActualQuartetRaisedFiniteCokerNative31
import HigherReconstruction.DiagonalBRTVActualCommonQuartetCokerEta31

/-! The small original-universe route has the canonical Coker
normalization. Cancel the same faithful Hom-up functor after
comparing the actual small path, its raised path, the original
large quartet, and the already verified canonical η. -/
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


def actualQuartetSmallCokerEta31 :
    (actualSYCokerSmallRouteViaFiniteQuartet31
      s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn).originalHZeroEquiv31.functor ≅
      actualSYReferenceLiteralCokerFunctor31 k s a := by
  let T := (actualSYReferenceSingularity31 k (R:=R)).model.dg
  let Up := liftOriginalHZeroFunctor31 (ordinary F).model.dg
  exact downLiftedOriginalHZeroNatIso31 T _ _
    (actualQuartetSmallVsRaisedCokerHZero31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn ≪≫
      Functor.isoWhiskerLeft Up
        (actualQuartetRaisedSmallVsLargeCokerHZero31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn) ≪≫
      actualCommonQuartetCokerLiftedEta31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn)

#print axioms actualQuartetSmallCokerEta31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
