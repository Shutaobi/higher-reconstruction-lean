import HigherReconstruction.DiagonalBRTVNativeAllKoszulSecondOrdinaryFunctorFac31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulOrdinaryLocalization31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulSecondNatIsoOfRaw31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstDrinfeldRProjectiveRead31

/-! The right genuine strict dg leg has the same ordinary comparison
as the two verified quotient projections. Use the identical
projective raw arrows, then descend the exact natural isomorphism. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
open TableHomLift31 (strictConeFunctorHZero31)
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (Q : NativeAllKoszulPerfectFree31 s)
variable (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F)
variable (Q₂ : ActualKoszulCohsSecondDrinfeldLiftModel31 s Q₁)
variable (a : Affine F)
variable (h₁ : (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q₁).IsLocalization
  (actualKoszulCohsHZeroQuasi31 F))
variable (h₂ : (actualKoszulCohsSecondDrinfeldHZeroIngress31 s Q₁ Q₂).IsLocalization
  (actualKoszulCohsSecondDrinfeldNativeW31 s Q₁ a h₁))
set_option maxRecDepth 4700

abbrev nativeAllKoszulSecondRightHZero31 :=
  strictConeFunctorHZero31 (nativeAllKoszulSecondStrictActual31 s Q Q₁ Q₂)

def nativeAllKoszulSecondRightOrdinaryIso31 (h : NativeAllKoszulPublishedVerdier31 s Q) :
    nativeAllKoszulSecondRightHZero31 s Q Q₁ Q₂ ⋙ (nativeAllKoszulOrdinaryExactEquiv31 s Q h).functor ≅
      (actualKoszulCohsSecondDrinfeldLiftNativeEquiv31 s Q₁ Q₂ a h₁ h₂).functor := by
  let Z := actualKoszulCohsStrictToHZero31 F
  let J₁ := actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q₁
  let J₂ := actualKoszulCohsSecondDrinfeldHZeroIngress31 s Q₁ Q₂
  let E₁ := (actualKoszulCohsFirstDrinfeldLiftNativeEquiv31 Q₁ a h₁).functor
  let E₂ := (actualKoszulCohsSecondDrinfeldLiftNativeEquiv31 s Q₁ Q₂ a h₁ h₂).functor
  let E := (nativeAllKoszulOrdinaryExactEquiv31 s Q h).functor
  let L := nativeAllKoszulSecondRightHZero31 s Q Q₁ Q₂
  let J := nativeAllKoszulOrdinaryIngress31 s Q
  let I := actualKoszulCohsStrictInclusion31 F
  let P := qKoszulPerf31 s
  let l : Z ⋙ (J₁ ⋙ (J₂ ⋙ (L ⋙ E))) ≅ I ⋙ (q31 F ⋙ P) :=
    Functor.isoWhiskerLeft Z (Functor.isoWhiskerLeft J₁ (Functor.associator J₂ L E).symm) ≪≫
      Functor.isoWhiskerLeft Z (Functor.associator J₁ (J₂ ⋙ L) E).symm ≪≫
      (Functor.associator Z (J₁ ⋙ (J₂ ⋙ L)) E).symm ≪≫
      Functor.isoWhiskerRight (nativeAllKoszulSecondOrdinary_functor_iso31 s Q Q₁ Q₂) E ≪≫
      Functor.associator I J E ≪≫
      Functor.isoWhiskerLeft I (nativeAllKoszulOrdinaryExactEquiv_fac31 s Q h)
  let r : Z ⋙ (J₁ ⋙ (J₂ ⋙ E₂)) ≅ I ⋙ (q31 F ⋙ P) :=
    Functor.isoWhiskerLeft Z (Functor.isoWhiskerLeft J₁
      (actualKoszulCohsSecondDrinfeldLiftIngressNativeFac31 s Q₁ Q₂ a h₁ h₂)) ≪≫
      (Functor.associator Z J₁ (E₁ ⋙ P)).symm ≪≫
      (Functor.associator (Z ⋙ J₁) E₁ P).symm ≪≫
      Functor.isoWhiskerRight (actualKoszulCohsFirstDrinfeldNativeStrictFac31 Q₁ a h₁) P ≪≫
      Functor.associator I (q31 F) P
  exact nativeAllKoszulSecondNatIsoOfRaw31 s Q₁ Q₂ a h₁ h₂ (L ⋙ E) E₂ (l ≪≫ r.symm)

#print axioms nativeAllKoszulSecondRightOrdinaryIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
