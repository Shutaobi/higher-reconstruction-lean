import HigherReconstruction.DiagonalBRTVActualSYLiteralSmallRouteViaFiniteQuartet31
import HigherReconstruction.DiagonalBRTVActualSYReferencePre31
import HigherReconstruction.DiagonalBRTVNativeTestPeriodicShifts31

/-! Actual named applicability of pretriangulatedness to the same
ordinary literal table, via the verified small original-universe
quartet (not an arbitrary alternative enhancement). Named external
localization and finite CW/MCM inputs remain explicit. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh BoundedQuotient PointRecovery.Morita KoszulBounded31
open SYStalk.OmegaCup31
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
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

include s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn

theorem actualLiteralPretriangulatedViaSmallRoute31 : (ordinary F).model.dg.Pretriangulated :=
  ((actualSYLiteralSmallRouteViaFiniteQuartet31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn).pre).mp
    (actualSY_referencePretriangulated_of_CW31 k s hCW)

theorem actualLiteralPeriodicShiftsViaSmallRoute31 :
    (actualNativeTestPeriodicCat31 (ordinary F).model.dg).Shifts :=
  actualNativeTestPeriodicShifts31 (ordinary F).model.dg
    (actualLiteralPretriangulatedViaSmallRoute31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn).1

#print axioms actualLiteralPretriangulatedViaSmallRoute31
#print axioms actualLiteralPeriodicShiftsViaSmallRoute31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
