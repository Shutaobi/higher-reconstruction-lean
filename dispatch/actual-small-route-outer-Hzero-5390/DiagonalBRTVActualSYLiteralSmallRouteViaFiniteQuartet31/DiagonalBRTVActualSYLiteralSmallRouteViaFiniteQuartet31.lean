import HigherReconstruction.DiagonalBRTVActualQuartetFiniteRaisedOuterQE31
import HigherReconstruction.DiagonalBRTVActualQuartetFiniteRaisedInnerQE31

/-! A candidate for the original-universe dg comparison. The
four direct arrows have *literally Hom-raised small tables* at
both endpoints, hence can each use the existing 5014 lowering.
No intrinsically large intermediate object is lowered by fiat.
The agreement of this new route's H⁰ with the checked 5327
normalization is proved by its vertical comparison separately. -/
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


def actualSYLiteralSmallRouteViaFiniteQuartet31 :
    Route (actualSYReferenceSingularity31 k (R:=R)).model (ordinary F).model :=
  Route.viaCommonQuartet31
    (downLiftedQuasiEquivalence31
      (actualQuartetFiniteRaisedCWQE31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn))
    (downLiftedQuasiEquivalence31
      (actualQuartetFiniteRaisedWordQE31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn))
    (downLiftedQuasiEquivalence31
      (actualQuartetFiniteRaisedProjectiveQE31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn))
    (downLiftedQuasiEquivalence31
      (actualQuartetFiniteRaisedFoldQE31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn))

def actualSYCokerSmallRouteViaFiniteQuartet31 :
    Route (ordinary F).model (actualSYReferenceSingularity31 k (R:=R)).model :=
  (actualSYLiteralSmallRouteViaFiniteQuartet31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn).symm

#print axioms actualSYLiteralSmallRouteViaFiniteQuartet31
#print axioms actualSYCokerSmallRouteViaFiniteQuartet31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
