import HigherReconstruction.DiagonalBRTVActualQuartetFiniteVerticalQE31
import HigherReconstruction.DiagonalBRTVActualQuartetFiniteRaisedOuterQE31
import HigherReconstruction.DiagonalBRTVQuartetOuterQEVerticalOfEmbedding31

/-! Outer ordinary comparison squares read the literal
precomposition by the actual vertical inclusions on all grades. -/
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


def actualQuartetFiniteRaisedCWVerticalExact31 :=
  quartetOuterQEVerticalOfEmbedding31
    (actualQuartetFiniteWordVerticalQE31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn)
    (nativeWordCWQuasiEquiv31 k s hCW)
    (actualQuartetFiniteRaisedCWQE31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn) rfl

def actualQuartetFiniteRaisedFoldVerticalExact31 :=
  quartetOuterQEVerticalOfEmbedding31
    (actualQuartetFiniteProjectiveVerticalQE31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn)
    (actualKoszulCohsSecondDrinfeldFoldQuasiEquiv_of_directCoker31 s Q₁ Q₂ a h₁ h₂ hCW d hcard hObj hOn)
    (actualQuartetFiniteRaisedFoldQE31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn) rfl

#print axioms actualQuartetFiniteRaisedCWVerticalExact31
#print axioms actualQuartetFiniteRaisedFoldVerticalExact31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
