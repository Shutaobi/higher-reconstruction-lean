import HigherReconstruction.DiagonalBRTVNativeAllKoszulProjectiveHZeroIsoOfRaw31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsSecondDrinfeldFoldLiftNativeComparison31

/-! Descend exact comparisons on actual projective strict chain maps
through both of the already specified ordinary quotients. No extra
identification of a source category or denominator is taken as input. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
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
  let J₁ := actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q₁
  let J₂ := actualKoszulCohsSecondDrinfeldHZeroIngress31 s Q₁ Q₂
  let W₁ := actualKoszulCohsHZeroQuasi31 F
  let W₂ := actualKoszulCohsSecondDrinfeldNativeW31 s Q₁ a h₁
  letI : J₁.IsLocalization W₁ := h₁
  letI : J₂.IsLocalization W₂ := h₂
  let e₀ := nativeAllKoszulProjectiveHZeroIsoOfRaw31 (J₁ ⋙ (J₂ ⋙ G)) (J₁ ⋙ (J₂ ⋙ H)) e
  let e₁ := Localization.liftNatIso J₁ W₁ _ _ (J₂ ⋙ G) (J₂ ⋙ H) e₀
  exact Localization.liftNatIso J₂ W₂ _ _ G H e₁

#print axioms nativeAllKoszulSecondNatIsoOfRaw31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
