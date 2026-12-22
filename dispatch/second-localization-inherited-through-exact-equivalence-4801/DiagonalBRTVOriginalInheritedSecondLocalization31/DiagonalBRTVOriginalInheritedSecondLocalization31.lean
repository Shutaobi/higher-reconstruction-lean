import Mathlib.CategoryTheory.Localization.Equivalence

/-! Pull back the exact denominator class by a specified first
equivalence. The second comparison and its ordinary Fold readback
are forced by the two actual localization functors. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open CategoryTheory
variable {C D K U T : Type*} [Category C] [Category D] [Category K] [Category U] [Category T]

theorem originalLocalization_precompEquiv_inverseImage31 (E : C ≌ K)
    (W : MorphismProperty K) [W.RespectsIso] (Q : K ⥤ U) [Q.IsLocalization W] :
    (E.functor ⋙ Q).IsLocalization (W.inverseImage E.functor) := by
  let V := W.inverseImage E.functor
  let J := E.functor ⋙ Q
  have hMap : V = W.map E.inverse := W.inverseImage_equivalence_inverse_eq_map_functor E
  have hDen : W ≤ V.isoClosure.inverseImage E.inverse := by
    intro A B f hf
    apply V.le_isoClosure
    change V (E.inverse.map f)
    exact hMap.symm ▸ W.map_mem_map E.inverse f hf
  have hJ : V.IsInvertedBy J := by
    intro A B f hf
    exact Localization.inverts Q W (E.functor.map f) hf
  have hE : E.inverse ⋙ J ≅ Q :=
    (Functor.associator E.inverse E.functor Q).symm ≪≫
      Functor.isoWhiskerRight E.counitIso Q ≪≫ Functor.leftUnitor Q
  exact Functor.IsLocalization.of_equivalence_source Q W J V E.symm hDen hJ hE

def originalInheritedSecondLocalizationEquiv31 (E : C ≌ K)
    (W : MorphismProperty K) [W.RespectsIso] (Q : K ⥤ U) [Q.IsLocalization W]
    (J : C ⥤ D) (hJ : J.IsLocalization (W.inverseImage E.functor)) : D ≌ U := by
  let V := W.inverseImage E.functor
  let H := E.functor ⋙ Q
  letI : J.IsLocalization V := hJ
  letI : H.IsLocalization V := originalLocalization_precompEquiv_inverseImage31 E W Q
  exact Localization.uniq J H V

def originalInheritedSecondLocalization_fac31 (E : C ≌ K)
    (W : MorphismProperty K) [W.RespectsIso] (Q : K ⥤ U) [Q.IsLocalization W]
    (J : C ⥤ D) (hJ : J.IsLocalization (W.inverseImage E.functor)) :
    J ⋙ (originalInheritedSecondLocalizationEquiv31 E W Q J hJ).functor ≅ E.functor ⋙ Q := by
  let V := W.inverseImage E.functor
  let H := E.functor ⋙ Q
  letI : J.IsLocalization V := hJ
  letI : H.IsLocalization V := originalLocalization_precompEquiv_inverseImage31 E W Q
  exact Localization.compUniqFunctor J H V

def originalInheritedSecondLocalization_foldComparison31 (E : C ≌ K)
    (W : MorphismProperty K) [W.RespectsIso] (Q : K ⥤ U) [Q.IsLocalization W]
    (J : C ⥤ D) (hJ : J.IsLocalization (W.inverseImage E.functor))
    (H₁ : K ⥤ T) (H₂ : U ⥤ T) (fac : Q ⋙ H₂ ≅ H₁)
    (G₁ : C ⥤ T) (G₂ : D ⥤ T) (e₁ : G₁ ≅ E.functor ⋙ H₁) (e₂ : J ⋙ G₂ ≅ G₁) :
    G₂ ≅ (originalInheritedSecondLocalizationEquiv31 E W Q J hJ).functor ⋙ H₂ := by
  let V := W.inverseImage E.functor
  let E₂ := originalInheritedSecondLocalizationEquiv31 E W Q J hJ
  letI : J.IsLocalization V := hJ
  have β : J ⋙ (E₂.functor ⋙ H₂) ≅ G₁ :=
    (Functor.associator J E₂.functor H₂).symm ≪≫
      Functor.isoWhiskerRight (originalInheritedSecondLocalization_fac31 E W Q J hJ) H₂ ≪≫
      Functor.associator E.functor Q H₂ ≪≫ Functor.isoWhiskerLeft E.functor fac ≪≫ e₁.symm
  exact Localization.liftNatIso J V _ _ G₂ (E₂.functor ⋙ H₂) (e₂ ≪≫ β.symm)

#print axioms originalLocalization_precompEquiv_inverseImage31
#print axioms originalInheritedSecondLocalizationEquiv31
#print axioms originalInheritedSecondLocalization_fac31
#print axioms originalInheritedSecondLocalization_foldComparison31
end HigherReconstruction.PointRecovery.Morita
end
