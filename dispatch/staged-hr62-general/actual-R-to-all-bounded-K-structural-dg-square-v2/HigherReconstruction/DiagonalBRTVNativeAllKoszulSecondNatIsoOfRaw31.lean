import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstStrictProjectiveProjection31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsSecondDrinfeldFoldLiftNativeComparison31
import HigherReconstruction.DiagonalBRTVLocalizationLiftNatIsoViaEquiv31

/-! Descend the actual projective raw comparison using its native
ordinary localization and the exact chosen second ingress. This
does not use an unverified H⁰ class-surjectivity theorem. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
open TableHomLift31 (liftNatIsoViaEquiv31)
universe u v
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
variable (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F)
variable (Q₂ : ActualKoszulCohsSecondDrinfeldLiftModel31 s Q₁)
variable (a : Affine F)
variable (h₁ : (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q₁).IsLocalization
  (actualKoszulCohsHZeroQuasi31 F))
variable (h₂ : (actualKoszulCohsSecondDrinfeldHZeroIngress31 s Q₁ Q₂).IsLocalization
  (actualKoszulCohsSecondDrinfeldNativeW31 s Q₁ a h₁))
variable {D : Type v} [_root_.CategoryTheory.Category D]
set_option maxRecDepth 4700

def nativeAllKoszulSecondNatIsoOfRaw31
    (G H : Table.OriginalHZeroObj31 Q₂.dg ⥤ D)
    (e : actualKoszulCohsStrictToHZero31 F ⋙ (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q₁ ⋙
      (actualKoszulCohsSecondDrinfeldHZeroIngress31 s Q₁ Q₂ ⋙ G)) ≅
      actualKoszulCohsStrictToHZero31 F ⋙ (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q₁ ⋙
        (actualKoszulCohsSecondDrinfeldHZeroIngress31 s Q₁ Q₂ ⋙ H))) : G ≅ H := by
  let Z := actualKoszulCohsStrictToHZero31 F
  let J₁ := actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q₁
  let J₂ := actualKoszulCohsSecondDrinfeldHZeroIngress31 s Q₁ Q₂
  let J := actualKoszulCohsFirstDrinfeldLiftStrictHZero31 Q₁
  let W₂ := actualKoszulCohsSecondDrinfeldNativeW31 s Q₁ a h₁
  letI : J₂.IsLocalization W₂ := h₂
  let e₀ : J ⋙ (J₂ ⋙ G) ≅ J ⋙ (J₂ ⋙ H) :=
    Functor.associator Z J₁ (J₂ ⋙ G) ≪≫ e ≪≫ (Functor.associator Z J₁ (J₂ ⋙ H)).symm
  let e₁ := liftNatIsoViaEquiv31 (actualKoszulCohsProjectiveQ31 F) (actualKoszulCohsProjectiveQuasi31 F)
    (actualKoszulCohsFirstStrictProjectiveEquiv31 Q₁ a h₁) J
    (actualKoszulCohsFirstStrictProjectiveFac31 Q₁ a h₁) (J₂ ⋙ G) (J₂ ⋙ H) e₀
  exact Localization.liftNatIso J₂ W₂ _ _ G H e₁

#print axioms nativeAllKoszulSecondNatIsoOfRaw31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
