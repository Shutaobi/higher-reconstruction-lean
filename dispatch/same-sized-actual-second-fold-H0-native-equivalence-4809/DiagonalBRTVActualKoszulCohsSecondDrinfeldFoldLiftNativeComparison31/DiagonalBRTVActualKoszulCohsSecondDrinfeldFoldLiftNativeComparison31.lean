import HigherReconstruction.DiagonalBRTVActualKoszulCohsSecondDrinfeldFoldDownHZero31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstDrinfeldFoldLiftNativeComparison31
import HigherReconstruction.DiagonalBRTVNativeKoszulActualFoldAfterPerf31
import HigherReconstruction.DiagonalBRTVOriginalInheritedSecondLocalization31

/-! Read the same genuine second Drinfeld Fold in the actual native
second category. The two named free-quotient H⁰ localization laws
are explicit; the comparison E₂ and the Fold natural iso are derived. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita KoszulBounded31
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
variable (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F)
variable (Q₂ : ActualKoszulCohsSecondDrinfeldLiftModel31 s Q₁)
set_option maxRecDepth 4300

abbrev actualKoszulCohsSecondDrinfeldNativeW31 (a : Affine F)
    (h₁ : (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q₁).IsLocalization
      (actualKoszulCohsHZeroQuasi31 F)) : MorphismProperty (Table.OriginalHZeroObj31 Q₁.dg) :=
  (nativeKoszulPerfectConeFamily31 s).inverseImage
    (actualKoszulCohsFirstDrinfeldLiftNativeEquiv31 Q₁ a h₁).functor

def actualKoszulCohsSecondDrinfeldLiftNativeEquiv31 (a : Affine F)
    (h₁ : (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q₁).IsLocalization
      (actualKoszulCohsHZeroQuasi31 F))
    (h₂ : (actualKoszulCohsSecondDrinfeldHZeroIngress31 s Q₁ Q₂).IsLocalization
      (actualKoszulCohsSecondDrinfeldNativeW31 s Q₁ a h₁)) :
    Table.OriginalHZeroObj31 Q₂.dg ≌ nativeKoszulSecondDerived31 s := by
  let W := nativeKoszulPerfectConeFamily31 s
  letI : W.RespectsIso := MorphismProperty.map_respectsIso (perfectCone31 R) (qAc R ⋙ nativeKoszulDerived31 s)
  exact originalInheritedSecondLocalizationEquiv31 (actualKoszulCohsFirstDrinfeldLiftNativeEquiv31 Q₁ a h₁)
    W (qKoszulPerf31 s) (actualKoszulCohsSecondDrinfeldHZeroIngress31 s Q₁ Q₂) h₂

def actualKoszulCohsSecondDrinfeldLiftIngressNativeFac31 (a : Affine F)
    (h₁ : (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q₁).IsLocalization
      (actualKoszulCohsHZeroQuasi31 F))
    (h₂ : (actualKoszulCohsSecondDrinfeldHZeroIngress31 s Q₁ Q₂).IsLocalization
      (actualKoszulCohsSecondDrinfeldNativeW31 s Q₁ a h₁)) :
    actualKoszulCohsSecondDrinfeldHZeroIngress31 s Q₁ Q₂ ⋙
      (actualKoszulCohsSecondDrinfeldLiftNativeEquiv31 s Q₁ Q₂ a h₁ h₂).functor ≅
    (actualKoszulCohsFirstDrinfeldLiftNativeEquiv31 Q₁ a h₁).functor ⋙ qKoszulPerf31 s := by
  let W := nativeKoszulPerfectConeFamily31 s
  letI : W.RespectsIso := MorphismProperty.map_respectsIso (perfectCone31 R) (qAc R ⋙ nativeKoszulDerived31 s)
  exact originalInheritedSecondLocalization_fac31 (actualKoszulCohsFirstDrinfeldLiftNativeEquiv31 Q₁ a h₁)
    W (qKoszulPerf31 s) (actualKoszulCohsSecondDrinfeldHZeroIngress31 s Q₁ Q₂) h₂

def actualKoszulCohsSecondDrinfeldFoldLiftNativeComparison31 (a : Affine F)
    (h₁ : (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q₁).IsLocalization
      (actualKoszulCohsHZeroQuasi31 F))
    (h₂ : (actualKoszulCohsSecondDrinfeldHZeroIngress31 s Q₁ Q₂).IsLocalization
      (actualKoszulCohsSecondDrinfeldNativeW31 s Q₁ a h₁)) :
    actualKoszulCohsSecondDrinfeldFoldDownHZero31 s Q₁ Q₂ a ≅
      (actualKoszulCohsSecondDrinfeldLiftNativeEquiv31 s Q₁ Q₂ a h₁ h₂).functor ⋙
      nativeKoszulActualFoldAfterPerf31 s a := by
  let W := nativeKoszulPerfectConeFamily31 s
  letI : W.RespectsIso := MorphismProperty.map_respectsIso (perfectCone31 R) (qAc R ⋙ nativeKoszulDerived31 s)
  exact originalInheritedSecondLocalization_foldComparison31
    (actualKoszulCohsFirstDrinfeldLiftNativeEquiv31 Q₁ a h₁) W (qKoszulPerf31 s)
    (actualKoszulCohsSecondDrinfeldHZeroIngress31 s Q₁ Q₂) h₂
    (actualKoszulCohsDerivedFoldOnK31 a) (nativeKoszulActualFoldAfterPerf31 s a)
    (eqToIso (nativeKoszulActualFoldAfterPerf_fac31 s a))
    (actualKoszulCohsFirstDrinfeldFoldLiftHZero31 Q₁) (actualKoszulCohsSecondDrinfeldFoldDownHZero31 s Q₁ Q₂ a)
    (actualKoszulCohsFirstDrinfeldFoldLiftNativeComparison31 Q₁ a h₁)
    (actualKoszulCohsSecondDrinfeldFoldPreDownHZero31 s Q₁ Q₂ a)

#print axioms actualKoszulCohsSecondDrinfeldLiftNativeEquiv31
#print axioms actualKoszulCohsSecondDrinfeldLiftIngressNativeFac31
#print axioms actualKoszulCohsSecondDrinfeldFoldLiftNativeComparison31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
