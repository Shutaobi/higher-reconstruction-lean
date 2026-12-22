import D5ActualOriginalCechAugmentationLocalPreimages
import D5ActualOriginalCechAugmentationMatchingPreimages
import D5ActualOriginalCechProductModuleSheaf
import D5ActualModuleSectionsGluing

/-! The original augmented row identifies the original module T on
each open with the degree-zero kernel of its section complex. This
uses the very same coefficient sheaf and genuine chart intersections.
No claim of exactness after global sections in positive degree. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)

theorem nativeD5OriginalCechSectionAugmentation_preimageUnique
    (V : (literalSixChartScheme K).Opens) (c : NativeD5OriginalCechSectionSlots K T V 0)
    (closed : nativeD5OriginalCechSectionDifferential K T V 0 c = 0) :
    ∃! x : chartSections V T, nativeD5OriginalCechSectionAugmentation K T V x = c := by
  let U (a : Fin 6) := V ⊓ nativeD5OriginalSixOrderedAtlas K a
  let inc (a : Fin 6) : U a ≤ V := inf_le_left
  have cover : V ≤ ⨆ a, U a := by
    intro p hp
    have htop : p ∈ (⨆ a : Fin 6, nativeD5OriginalSixOrderedAtlas K a) := by
      simp [nativeD5OriginalSixOrderedAtlas_cover K]
    obtain ⟨a, ha⟩ := TopologicalSpace.Opens.mem_iSup.mp htop
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨a, ⟨hp, ha⟩⟩
  have h (a : Fin 6) : ∃ x : chartSections (U a) T,
      nativeD5OriginalCechSectionAugmentation K T (U a) x =
        nativeD5OriginalCechSectionOpenRestriction K T (inc a) 0 c :=
    nativeD5OriginalCechSectionAugmentation_preimageOnAtlas K T V c closed a
  let s (a : Fin 6) : chartSections (U a) T := (h a).choose
  have hr (a : Fin 6) : nativeD5OriginalCechSectionAugmentation K T (U a) (s a) =
      nativeD5OriginalCechSectionOpenRestriction K T (inc a) 0 c := (h a).choose_spec
  obtain ⟨x, hx, _⟩ := nativeActualModuleSections_glue_unique T U V inc cover s
    (fun a b => nativeD5OriginalCechAugmentation_matchingPreimages K T
      (inc a) (inc b) c (s a) (s b) (hr a) (hr b))
  have read : nativeD5OriginalCechSectionAugmentation K T V x = c := by
    let E := nativeD5OriginalCechProductModuleSheaf K T 0
    refine nativeActualModuleSections_eq_of_restrictions E U V inc cover
      (nativeD5OriginalCechSectionAugmentation K T V x) c ?_
    intro a
    exact (nativeD5OriginalCechSectionAugmentation_openRestriction K T (inc a) x).trans
      ((congrArg (fun y => nativeD5OriginalCechSectionAugmentation K T (U a) y) (hx a)).trans (hr a))
  exact ⟨x, read, fun y hy =>
    nativeD5OriginalCechSectionAugmentation_injective K T V (hy.trans read.symm)⟩

#print axioms nativeD5OriginalCechSectionAugmentation_preimageUnique
end HigherReconstruction.D5ActualAffine
end
