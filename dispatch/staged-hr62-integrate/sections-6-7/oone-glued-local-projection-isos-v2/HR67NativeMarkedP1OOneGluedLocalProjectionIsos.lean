import HigherReconstruction.HR67NativeMarkedP1OOneGluedEvaluatedPullback
import HigherReconstruction.HR67NativeMarkedP1OOneChartSectionIsos
import HigherReconstruction.HR67SameFActualModuleDirectImageIso

/-! On an open of either actual standard chart, the opposite leg of
the evaluated global gluing is an isomorphism. The two exact frame
projections of that same sheaf are consequently isomorphisms on the
respective opens. This uses the genuine structure ring maps of the
marked intersection and keeps the right-hand positive twist. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open NativeActualRelativeSectionUnit
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u

private theorem nativeSameFMarkedP1OOneEvaluatedPushedStructureUnit_isIso
    {X Y Z : Scheme.{u}} (i : Y ⟶ X) (q : Z ⟶ Y) (W : X.Opens)
    (h : IsIso (q.app (i ⁻¹ᵁ W))) :
    IsIso ((SheafOfModules.evaluation.{u} X.ringCatSheaf (op W)).map
      (nativeSameFActualModuleDirectImageMap i (nativeActualRelativeStructureUnit q).toDirectImageHom)) := by
  let E := SheafOfModules.evaluation.{u} X.ringCatSheaf (op W)
  let S := X.ringCatSheaf.val.obj (op W)
  let f := nativeSameFActualModuleDirectImageMap i (nativeActualRelativeStructureUnit q).toDirectImageHom
  let F := forget (ModuleCat.{u} S)
  letI : IsIso (q.app (i ⁻¹ᵁ W)) := h
  have read : F.map (E.map f) = (forget CommRingCat.{u}).map (q.app (i ⁻¹ᵁ W)) := by
    funext x
    rfl
  haveI : IsIso (F.map (E.map f)) := by
    rw [read]
    infer_instance
  exact isIso_of_reflects_iso (E.map f) F

variable (R : Type u) [CommRing R]

local instance nativeSameFMarkedP1OOneLocalProjectionChartOpen (b : Bool) : IsOpenImmersion (lineInclude R b) :=
  lineInclude_isOpen R b

theorem nativeSameFMarkedP1OOneLeftOverlap_evaluated_isIso (W : (markedP1 R).Opens)
    (hW : W ≤ (lineInclude R true).opensRange) :
    IsIso ((nativeSameFMarkedP1OOneEvaluation R W).map (nativeSameFMarkedP1OOneLeftOverlap R)) := by
  let i := lineInclude R false
  let q := lineLeft R
  let E := nativeSameFMarkedP1OOneEvaluation R W
  let f := nativeSameFActualModuleDirectImageMap i (nativeActualRelativeStructureUnit q).toDirectImageHom
  let c := nativeSameFActualModuleDirectImageCompositeIso i q (nativeStructureModule (lineCommon R))
  letI : IsIso (E.map f) :=
    nativeSameFMarkedP1OOneEvaluatedPushedStructureUnit_isIso i q W
      (nativeSameFMarkedP1OOneRightChart_sectionIsos R W hW).2
  change IsIso (E.map (f ≫ c.inv))
  simpa only [Functor.map_comp] using (inferInstance : IsIso (E.map f ≫ E.map c.inv))

theorem nativeSameFMarkedP1OOneRightOverlap_evaluated_isIso (W : (markedP1 R).Opens)
    (hW : W ≤ (lineInclude R false).opensRange) :
    IsIso ((nativeSameFMarkedP1OOneEvaluation R W).map (nativeSameFMarkedP1OOneRightOverlap R)) := by
  let i := lineInclude R true
  let q := lineRight R
  let d := nativeSameFMarkedP1OOneCommonIncl R
  let O := nativeStructureModule (lineCommon R)
  let E := nativeSameFMarkedP1OOneEvaluation R W
  let f := nativeSameFActualModuleDirectImageMap i (nativeActualRelativeStructureUnit q).toDirectImageHom
  let c := nativeSameFActualModuleDirectImageCompositeIso i q O
  let h : q ≫ i = d := (lineOverlap_agrees R).symm
  let a := eqToIso (congrArg
    (fun k : lineCommon R ⟶ markedP1 R => nativeActualModuleDirectImage k O) h)
  let t := nativeSameFActualModuleDirectImageIso d (nativeSameFMarkedP1OOneOverlapModuleIso R)
  letI : IsIso (E.map f) :=
    nativeSameFMarkedP1OOneEvaluatedPushedStructureUnit_isIso i q W
      (nativeSameFMarkedP1OOneLeftChart_sectionIsos R W hW).2
  change IsIso (E.map (((f ≫ c.inv) ≫ a.hom) ≫ t.hom))
  simpa only [Functor.map_comp] using
    (inferInstance : IsIso (((E.map f ≫ E.map c.inv) ≫ E.map a.hom) ≫ E.map t.hom))

theorem nativeSameFMarkedP1OOneLeftFrame_evaluated_isIso (W : (markedP1 R).Opens)
    (hW : W ≤ (lineInclude R false).opensRange) :
    IsIso ((nativeSameFMarkedP1OOneEvaluation R W).map (nativeSameFMarkedP1OOneLeftFrame R)) := by
  letI : IsIso ((nativeSameFMarkedP1OOneEvaluation R W).map (nativeSameFMarkedP1OOneRightOverlap R)) :=
    nativeSameFMarkedP1OOneRightOverlap_evaluated_isIso R W hW
  exact (nativeSameFMarkedP1OOneGluedEvaluated_isPullback R W).isIso_fst_of_isIso

theorem nativeSameFMarkedP1OOneRightFrame_evaluated_isIso (W : (markedP1 R).Opens)
    (hW : W ≤ (lineInclude R true).opensRange) :
    IsIso ((nativeSameFMarkedP1OOneEvaluation R W).map (nativeSameFMarkedP1OOneRightFrame R)) := by
  letI : IsIso ((nativeSameFMarkedP1OOneEvaluation R W).map (nativeSameFMarkedP1OOneLeftOverlap R)) :=
    nativeSameFMarkedP1OOneLeftOverlap_evaluated_isIso R W hW
  exact (nativeSameFMarkedP1OOneGluedEvaluated_isPullback R W).isIso_snd_of_isIso

#print axioms nativeSameFMarkedP1OOneLeftOverlap_evaluated_isIso
#print axioms nativeSameFMarkedP1OOneRightOverlap_evaluated_isIso
#print axioms nativeSameFMarkedP1OOneLeftFrame_evaluated_isIso
#print axioms nativeSameFMarkedP1OOneRightFrame_evaluated_isIso
end HigherReconstruction.D5ActualAffine
end
