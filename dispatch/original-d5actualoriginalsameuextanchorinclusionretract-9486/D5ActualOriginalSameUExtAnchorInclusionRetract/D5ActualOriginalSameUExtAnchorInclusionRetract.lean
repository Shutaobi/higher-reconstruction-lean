import D5ActualOriginalSameUExtAnchorFirstProjection

/-! The original singleton coordinate is the actual left coordinate
on each subopen of its anchor. It gives a retraction of the literal
inclusion there, without choosing a frame of T or a global split. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)
variable (c : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T) ⊤ 1)
variable (V : (literalSixChartScheme K).Opens) (a : Fin 6) (ha : V ≤ nativeD5OriginalSixOrderedAtlas K a)

local notation "E" => nativeD5OriginalSameUExtTwistedKernel K T c

def nativeD5OriginalSameUExtAnchorInclusionRetract :
    chartSections V E →ₗ[chartRing V] chartSections V T :=
  (nativeD5OriginalCechAnchorSingletonSectionEquiv K T V a ha).symm.toLinearMap.comp
    ((nativeD5OriginalSameUExtAnchorFirstProjection K T c a).val.app (op V)).hom

theorem nativeD5OriginalSameUExtAnchorInclusionRetract_read (z : chartSections V E) :
    nativeD5OriginalCechAnchorSingletonSectionEquiv K T V a ha
        (nativeD5OriginalSameUExtAnchorInclusionRetract K T c V a ha z) =
      (nativeD5OriginalSameUExtAnchorFirstProjection K T c a).val.app (op V) z := by
  let e := nativeD5OriginalCechAnchorSingletonSectionEquiv K T V a ha
  let y := (nativeD5OriginalSameUExtAnchorFirstProjection K T c a).val.app (op V) z
  change e (e.symm y) = y
  exact e.apply_symm_apply y

theorem nativeD5OriginalSameUExtAnchorInclusionRetract_inclusion (x : chartSections V T) :
    nativeD5OriginalSameUExtAnchorInclusionRetract K T c V a ha
        ((nativeD5OriginalSameUExtInclusion K T c).val.app (op V) x) = x := by
  let e := nativeD5OriginalCechAnchorSingletonSectionEquiv K T V a ha
  let z : chartSections V E := (nativeD5OriginalSameUExtInclusion K T c).val.app (op V) x
  let r := nativeD5OriginalSameUExtAnchorInclusionRetract K T c V a ha
  apply e.injective
  calc
    e (r z) = (nativeD5OriginalSameUExtAnchorFirstProjection K T c a).val.app (op V) z :=
      nativeD5OriginalSameUExtAnchorInclusionRetract_read K T c V a ha z
    _ = (nativeD5OriginalCechAugmentationLeg K T (nativeD5OriginalCechAnchorSingletonIndex a).val).val.app
        (op V) x := nativeD5OriginalSameUExtAnchorFirstProjection_inclusion_sections K T c a V x
    _ = e x := rfl

#print axioms nativeD5OriginalSameUExtAnchorInclusionRetract
#print axioms nativeD5OriginalSameUExtAnchorInclusionRetract_read
#print axioms nativeD5OriginalSameUExtAnchorInclusionRetract_inclusion
end HigherReconstruction.D5ActualAffine
end
