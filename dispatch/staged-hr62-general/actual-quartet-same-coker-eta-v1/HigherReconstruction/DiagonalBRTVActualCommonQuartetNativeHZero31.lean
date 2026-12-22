import HigherReconstruction.DiagonalBRTVNativeWordAllKoszulAfterPerfComparison31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulSecondRightOrdinaryComparison31
import HigherReconstruction.DiagonalBRTVOriginalHZeroCancelWhiskerEquiv31

/-! Compare the two actual H⁰ arrows into the same Q_all from the
native R singularity. This is the middle square of the checked
quartet, on the original two ordinary localization factors. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh BoundedQuotient KoszulBounded31 PointRecovery.Morita
open TableHomLift31 (originalHZeroCancelRightViaEquiv31)
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (Q : NativeAllKoszulPerfectFree31 s)
variable (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F)
variable (Q₂ : ActualKoszulCohsSecondDrinfeldLiftModel31 s Q₁) (a : Affine F)
variable (h₁ : (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q₁).IsLocalization
  (actualKoszulCohsHZeroQuasi31 F))
variable (h₂ : (actualKoszulCohsSecondDrinfeldHZeroIngress31 s Q₁ Q₂).IsLocalization
  (actualKoszulCohsSecondDrinfeldNativeW31 s Q₁ a h₁))
set_option maxRecDepth 4700

abbrev actualCommonQuartetNativeHZeroLeft31 :=
  nativeWordAllKoszulSourceFromSecond31 (k:=k) (R:=R) ⋙ nativeWordAllKoszulLeftHZero31 s Q

abbrev actualCommonQuartetNativeHZeroRight31 :=
  nativeKoszulAfterPerf31 s ⋙
    ((actualKoszulCohsSecondDrinfeldLiftNativeEquiv31 s Q₁ Q₂ a h₁ h₂).inverse ⋙
      nativeAllKoszulSecondRightHZero31 s Q Q₁ Q₂)

def actualCommonQuartetNativeHZeroIso31 (hK : NativeAllKoszulPublishedVerdier31 s Q) :
    actualCommonQuartetNativeHZeroLeft31 s Q ≅
      actualCommonQuartetNativeHZeroRight31 s Q Q₁ Q₂ a h₁ h₂ := by
  let E := nativeAllKoszulOrdinaryExactEquiv31 s Q hK
  let P := actualKoszulCohsSecondDrinfeldLiftNativeEquiv31 s Q₁ Q₂ a h₁ h₂
  let H := nativeAllKoszulSecondRightHZero31 s Q Q₁ Q₂
  let N := nativeKoszulAfterPerf31 s
  let r : (N ⋙ (P.inverse ⋙ H)) ⋙ E.functor ≅ N :=
    Functor.associator N (P.inverse ⋙ H) E.functor ≪≫
      Functor.isoWhiskerLeft N (Functor.associator P.inverse H E.functor) ≪≫
      Functor.isoWhiskerLeft N (Functor.isoWhiskerLeft P.inverse
        (nativeAllKoszulSecondRightOrdinaryIso31 s Q Q₁ Q₂ a h₁ h₂ hK)) ≪≫
      Functor.isoWhiskerLeft N P.counitIso ≪≫ Functor.rightUnitor N
  exact originalHZeroCancelRightViaEquiv31 E _ _
    (nativeWordAllKoszulAfterPerfComparison31 s Q hK ≪≫ r.symm)

#print axioms actualCommonQuartetNativeHZeroIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
