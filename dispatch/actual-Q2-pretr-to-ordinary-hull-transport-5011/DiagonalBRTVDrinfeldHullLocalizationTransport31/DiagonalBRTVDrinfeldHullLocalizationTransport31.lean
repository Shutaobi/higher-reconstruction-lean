import HigherReconstruction.DiagonalBRTVOriginalInheritedSecondLocalization31

/-! Descent from the actual pretriangulated-hull comparison. A
literal fully faithful target singleton inclusion is essentially
surjective by the same named hull equivalence and ingress square.
No localization predicate on the original J occurs among the inputs. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open CategoryTheory
variable {C D CH DH : Type*} [Category C] [Category D] [Category CH] [Category DH]

theorem drinfeldHullTargetCover_of_square31
    (L : C ⥤ DH) (J : C ⥤ D) (i : D ⥤ DH)
    (sq : L ≅ J ⋙ i) (hL : L.EssSurj) : i.EssSurj := by
  constructor
  intro Y
  obtain ⟨X,⟨e⟩⟩ := hL.mem_essImage Y
  exact ⟨J.obj X,⟨(sq.app X).symm ≪≫ e⟩⟩

theorem originalLocalization_of_drinfeldHull31
    (I : C ≌ CH) (W : MorphismProperty CH) [W.RespectsIso]
    (Φ : W.Localization ≌ DH) (J : C ⥤ D) (i : D ⥤ DH)
    [i.Full] [i.Faithful]
    (sq : (I.functor ⋙ W.Q) ⋙ Φ.functor ≅ J ⋙ i) :
    J.IsLocalization (W.inverseImage I.functor) := by
  let V := W.inverseImage I.functor
  let L₀ := I.functor ⋙ W.Q
  let L := L₀ ⋙ Φ.functor
  letI : L₀.IsLocalization V := originalLocalization_precompEquiv_inverseImage31 I W W.Q
  letI : L.IsLocalization V := Functor.IsLocalization.of_equivalence_target L₀ V L Φ (Iso.refl L)
  have hi : i.EssSurj := drinfeldHullTargetCover_of_square31 L J i sq (Localization.essSurj L V)
  letI : i.IsEquivalence := { faithful := inferInstance, full := inferInstance, essSurj := hi }
  let E := i.asEquivalence
  have e : L ⋙ E.inverse ≅ J :=
    Functor.isoWhiskerRight sq E.inverse ≪≫ Functor.associator J i E.inverse ≪≫
      Functor.isoWhiskerLeft J E.unitIso.symm ≪≫ Functor.rightUnitor J
  exact Functor.IsLocalization.of_equivalence_target L V J E.symm e

#print axioms drinfeldHullTargetCover_of_square31
#print axioms originalLocalization_of_drinfeldHull31
end HigherReconstruction.PointRecovery.Morita
end
