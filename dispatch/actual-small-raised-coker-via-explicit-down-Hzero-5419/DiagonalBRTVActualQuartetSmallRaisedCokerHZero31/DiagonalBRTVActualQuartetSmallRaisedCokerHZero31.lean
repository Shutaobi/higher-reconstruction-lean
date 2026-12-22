import HigherReconstruction.DiagonalBRTVActualSYLiteralSmallRouteViaFiniteQuartet31
import HigherReconstruction.DiagonalBRTVQuartetDownLiftedCokerHZero31

/-! Specialize the exact directed-lowering H⁰ comparison to the four actual finite-support edges. -/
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


def actualSYRaisedFiniteCokerRoute31 :
    Route (liftHomCategory31 (ordinary F).model)
      (liftHomCategory31 (actualSYReferenceSingularity31 k (R:=R)).model) :=
  (Route.viaCommonQuartet31
    (actualQuartetFiniteRaisedCWQE31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn)
    (actualQuartetFiniteRaisedWordQE31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn)
    (actualQuartetFiniteRaisedProjectiveQE31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn)
    (actualQuartetFiniteRaisedFoldQE31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn)).symm

def actualQuartetSmallVsRaisedCokerHZero31 :=
  quartetDownLiftedCokerHZero31
    (actualQuartetFiniteRaisedCWQE31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn)
    (actualQuartetFiniteRaisedWordQE31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn)
    (actualQuartetFiniteRaisedProjectiveQE31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn)
    (actualQuartetFiniteRaisedFoldQE31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn)

#print axioms actualSYRaisedFiniteCokerRoute31
#print axioms actualQuartetSmallVsRaisedCokerHZero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
