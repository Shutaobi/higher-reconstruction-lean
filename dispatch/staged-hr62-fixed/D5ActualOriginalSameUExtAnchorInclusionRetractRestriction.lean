import D5ActualOriginalSameUExtAnchorInclusionRetract
import D5ActualOriginalCechSectionOpenRestriction

/-! Naturality of the actual left-coordinate retraction within one
fixed original anchor. The two sides use the same actual kernel
sections and restriction morphism, with no change of c. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)
variable (c : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T) ⊤ 1)

theorem nativeD5OriginalSameUExtAnchorInclusionRetract_restrict
    {V W : (literalSixChartScheme K).Opens} (h : W ≤ V)
    (a : Fin 6) (ha : V ≤ nativeD5OriginalSixOrderedAtlas K a)
    (z : chartSections V (nativeD5OriginalSameUExtTwistedKernel K T c)) :
    T.val.presheaf.map (homOfLE h).op
        (nativeD5OriginalSameUExtAnchorInclusionRetract K T c V a ha z) =
      nativeD5OriginalSameUExtAnchorInclusionRetract K T c W a (h.trans ha)
        ((nativeD5OriginalSameUExtTwistedKernel K T c).val.presheaf.map (homOfLE h).op z) := by
  let E := nativeD5OriginalSameUExtTwistedKernel K T c
  let s := nativeD5OriginalCechAnchorSingletonIndex a
  let A := nativeD5OriginalCechCoefficientSheaf K T s.val
  let p : E ⟶ A := nativeD5OriginalSameUExtAnchorFirstProjection K T c a
  let eV := nativeD5OriginalCechAnchorSingletonSectionEquiv K T V a ha
  let eW := nativeD5OriginalCechAnchorSingletonSectionEquiv K T W a (h.trans ha)
  let rV := nativeD5OriginalSameUExtAnchorInclusionRetract K T c V a ha
  let rW := nativeD5OriginalSameUExtAnchorInclusionRetract K T c W a (h.trans ha)
  let f : op V ⟶ op W := (homOfLE h).op
  let R := nativeD5OriginalCechCoefficientOpenRestriction K T h s.val
  let w : chartSections W E := E.val.presheaf.map f z
  let τ : E.val.presheaf ⟶ A.val.presheaf :=
    (PresheafOfModules.toPresheaf (literalSixChartScheme K).ringCatSheaf.val).map p.val
  have hp : R (p.val.app (op V) z) = p.val.app (op W) w :=
    (congrArg (fun g : E.val.presheaf.obj (op V) ⟶ A.val.presheaf.obj (op W) => g z)
      (τ.naturality f)).symm
  have he (x : chartSections V T) : eW (T.val.presheaf.map f x) = R (eV x) :=
    (nativeD5OriginalCechAugmentationLeg_openRestriction K T h s.val x).symm
  apply eW.injective
  calc
    eW (T.val.presheaf.map f (rV z)) = R (eV (rV z)) := he (rV z)
    _ = R (p.val.app (op V) z) :=
      congrArg (fun x : chartSections V A => R x)
        (nativeD5OriginalSameUExtAnchorInclusionRetract_read K T c V a ha z)
    _ = p.val.app (op W) w := hp
    _ = eW (rW w) :=
      (nativeD5OriginalSameUExtAnchorInclusionRetract_read K T c W a (h.trans ha) w).symm

#print axioms nativeD5OriginalSameUExtAnchorInclusionRetract_restrict
end HigherReconstruction.D5ActualAffine
end
