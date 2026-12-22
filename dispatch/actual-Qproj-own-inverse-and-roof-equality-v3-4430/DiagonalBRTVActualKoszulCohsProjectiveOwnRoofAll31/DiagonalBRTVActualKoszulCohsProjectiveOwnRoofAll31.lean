import HigherReconstruction.DiagonalBRTVActualKoszulCohsProjectiveOwnRoofWInv31

/-! Every arrow of the genuine projective-source localization itself
has a projective strict roof. This does not use an ambient equality. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh CategoryTheory
open DiagonalTower (Quasi)
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}

abbrev actualKoszulCohsProjectiveRoofObjs31 (F : P k I) :=
  Localization.Construction.objEquiv (actualKoszulCohsProjectiveQuasi31 F)

def ActualKoszulCohsProjectiveRoof31 (F : P k I) : MorphismProperty (actualKoszulCohsProjectiveDerived31 F) :=
  fun X Y f => ActualKoszulCohsProjectiveRoofAt31
    (A:=(actualKoszulCohsProjectiveRoofObjs31 F).symm X)
    (B:=(actualKoszulCohsProjectiveRoofObjs31 F).symm Y)
    (eqToHom ((actualKoszulCohsProjectiveRoofObjs31 F).right_inv X) ≫ f ≫
      eqToHom ((actualKoszulCohsProjectiveRoofObjs31 F).right_inv Y).symm)

omit [Fintype I] in
theorem actualKoszulCohsProjectiveRoof_onQ31 {A B : actualKoszulFiniteProjectiveObj31 F}
    (x : (actualKoszulCohsProjectiveQ31 F).obj A ⟶ (actualKoszulCohsProjectiveQ31 F).obj B) :
    ActualKoszulCohsProjectiveRoof31 F x ↔ ActualKoszulCohsProjectiveRoofAt31 x := by
  let Q := actualKoszulCohsProjectiveQ31 F
  change ActualKoszulCohsProjectiveRoofAt31
      (eqToHom (rfl : Q.obj A=Q.obj A) ≫ x ≫ eqToHom (rfl : Q.obj B=Q.obj B)) ↔
    ActualKoszulCohsProjectiveRoofAt31 x
  simp only [eqToHom_refl,Category.id_comp,Category.comp_id]

def actualKoszulCohsProjectiveRoof_stable31 (a : Affine F) :
    (ActualKoszulCohsProjectiveRoof31 F).IsStableUnderComposition where
  comp_mem := by
    intro X Y Z f g hf hg
    obtain ⟨A,rfl⟩ := (actualKoszulCohsProjectiveRoofObjs31 F).surjective X
    obtain ⟨B,rfl⟩ := (actualKoszulCohsProjectiveRoofObjs31 F).surjective Y
    obtain ⟨C,rfl⟩ := (actualKoszulCohsProjectiveRoofObjs31 F).surjective Z
    exact (actualKoszulCohsProjectiveRoof_onQ31 (A:=A) (B:=C) (f≫g)).2
      (actualKoszulCohsProjectiveRoofAt_comp31 a f g
        ((actualKoszulCohsProjectiveRoof_onQ31 (A:=A) (B:=B) f).1 hf)
        ((actualKoszulCohsProjectiveRoof_onQ31 (A:=B) (B:=C) g).1 hg))

theorem actualKoszulCohsProjectiveRoof_top31 (a : Affine F) :
    ActualKoszulCohsProjectiveRoof31 F = ⊤ := by
  letI := actualKoszulCohsProjectiveRoof_stable31 a
  apply Localization.Construction.morphismProperty_is_top (W:=actualKoszulCohsProjectiveQuasi31 F)
  · intro A B f
    exact (actualKoszulCohsProjectiveRoof_onQ31 ((actualKoszulCohsProjectiveQ31 F).map f)).2
      (actualKoszulCohsProjectiveRoof_map31 f)
  · intro _ _ s hs
    exact (actualKoszulCohsProjectiveRoof_onQ31 (Localization.Construction.wInv s hs)).2
      (actualKoszulCohsProjectiveRoof_wInv31 s hs)

theorem actualKoszulCohsProjective_everyArrow_roof31 (a : Affine F)
    {A B : actualKoszulFiniteProjectiveObj31 F}
    (x : (actualKoszulCohsProjectiveQ31 F).obj A ⟶ (actualKoszulCohsProjectiveQ31 F).obj B) :
    ActualKoszulCohsProjectiveRoofAt31 x := by
  apply (actualKoszulCohsProjectiveRoof_onQ31 x).1
  rw [actualKoszulCohsProjectiveRoof_top31 a]
  exact MorphismProperty.top_apply x

#print axioms actualKoszulCohsProjectiveRoof_top31
#print axioms actualKoszulCohsProjective_everyArrow_roof31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
