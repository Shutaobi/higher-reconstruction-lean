import D5ActualOriginalSameUExtAnchorNormalizedSection
import D5ActualOriginalSameUExtAnchorInclusionRetractRestriction

/-! The normalized local section works on the actual subopens of
a fixed original anchor and commutes with their restrictions.
Both coordinates determine the same actual middle section.
This is not a gluing of the local sections between anchors. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)
variable (c : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T) ⊤ 1)

theorem nativeD5OriginalSameUExtAnchorNormalizedSection_restrict
    (closed : nativeD5OriginalEndSheafTopDifferential K T 1 c = 0)
    {V W : (literalSixChartScheme K).Opens} (h : W ≤ V)
    (a : Fin 6) (ha : V ≤ nativeD5OriginalSixOrderedAtlas K a) (y : chartSections V T) :
    let E := nativeD5OriginalSameUExtTwistedKernel K T c
    E.val.presheaf.map (homOfLE h).op
        (nativeD5OriginalSameUExtAnchorNormalizedSection K T c V a ha closed y) =
      nativeD5OriginalSameUExtAnchorNormalizedSection K T c W a (h.trans ha) closed
        (T.val.presheaf.map (homOfLE h).op y) := by
  let E := nativeD5OriginalSameUExtTwistedKernel K T c
  let f : op V ⟶ op W := (homOfLE h).op
  let q := nativeD5OriginalSameUExtQuotient K T c
  let qV : chartSections V E →ₗ[chartRing V] chartSections V T := (q.val.app (op V)).hom
  let qW : chartSections W E →ₗ[chartRing W] chartSections W T := (q.val.app (op W)).hom
  let rV := nativeD5OriginalSameUExtAnchorInclusionRetract K T c V a ha
  let rW := nativeD5OriginalSameUExtAnchorInclusionRetract K T c W a (h.trans ha)
  let z : chartSections V E := nativeD5OriginalSameUExtAnchorNormalizedSection K T c V a ha closed y
  let y' : chartSections W T := T.val.presheaf.map f y
  let z' : chartSections W E := E.val.presheaf.map f z
  let w : chartSections W E :=
    nativeD5OriginalSameUExtAnchorNormalizedSection K T c W a (h.trans ha) closed y'
  let τ : E.val.presheaf ⟶ T.val.presheaf :=
    (PresheafOfModules.toPresheaf (literalSixChartScheme K).ringCatSheaf.val).map q.val
  have hz : rV z = 0 ∧ qV z = y :=
    nativeD5OriginalSameUExtAnchorNormalizedSection_reads K T c V a ha closed y
  have hw : rW w = 0 ∧ qW w = y' :=
    nativeD5OriginalSameUExtAnchorNormalizedSection_reads K T c W a (h.trans ha) closed y'
  have hr : rW z' = 0 := by
    calc
      _ = T.val.presheaf.map f (rV z) :=
        (nativeD5OriginalSameUExtAnchorInclusionRetract_restrict K T c h a ha z).symm
      _ = 0 := by rw [hz.1, map_zero]
  have hq : qW z' = y' := by
    have step : qW z' = T.val.presheaf.map f (qV z) :=
      congrArg (fun g : E.val.presheaf.obj (op V) ⟶ T.val.presheaf.obj (op W) => g z)
        (τ.naturality f)
    exact step.trans (congrArg (fun x : chartSections V T => T.val.presheaf.map f x) hz.2)
  change z' = w
  apply (nativeD5OriginalSameUExtAnchorCoordinates_bijective K T c W a (h.trans ha) closed).1
  exact Prod.ext (hr.trans hw.1.symm) (hq.trans hw.2.symm)

#print axioms nativeD5OriginalSameUExtAnchorNormalizedSection_restrict
end HigherReconstruction.D5ActualAffine
end
