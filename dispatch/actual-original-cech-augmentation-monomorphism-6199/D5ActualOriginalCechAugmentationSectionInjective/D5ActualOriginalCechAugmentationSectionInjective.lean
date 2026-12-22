import D5ActualOriginalCechAnchoredSectionLifts
import D5ActualOriginalCechSectionMapsOpenNaturality
import D5ActualOriginalFirstOrderedAtlas
import D5ActualModuleSectionsGluing

/-! The actual augmentation is injective on sections of every open:
equality restricts to the verified anchored injectivity on the
original chart intersections, and the original T is separated. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules) (V : (literalSixChartScheme K).Opens)

theorem nativeD5OriginalCechSectionAugmentation_injective :
    Function.Injective (nativeD5OriginalCechSectionAugmentation K T V) := by
  intro x y eq
  let U (a : Fin 6) := V ⊓ nativeD5OriginalSixOrderedAtlas K a
  have cover : V ≤ ⨆ a, U a := by
    intro p hp
    have htop : p ∈ (⨆ a : Fin 6, nativeD5OriginalSixOrderedAtlas K a) := by
      simp [nativeD5OriginalSixOrderedAtlas_cover K]
    obtain ⟨a, ha⟩ := TopologicalSpace.Opens.mem_iSup.mp htop
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨a, ⟨hp, ha⟩⟩
  refine nativeActualModuleSections_eq_of_restrictions T U V (fun _ => inf_le_left) cover x y ?_
  intro a
  let wv : U a ≤ V := inf_le_left
  let wa : U a ≤ nativeD5OriginalSixOrderedAtlas K a := inf_le_right
  have left := nativeD5OriginalCechSectionAugmentation_openRestriction K T wv x
  have right := nativeD5OriginalCechSectionAugmentation_openRestriction K T wv y
  have restrictEq := congrArg
    (fun z : NativeD5OriginalCechSectionSlots K T V 0 =>
      nativeD5OriginalCechSectionOpenRestriction K T wv 0 z) eq
  exact nativeD5OriginalCechAnchored_augmentation_injective K T (U a) a wa
    (left.symm.trans (restrictEq.trans right))

#print axioms nativeD5OriginalCechSectionAugmentation_injective
end HigherReconstruction.D5ActualAffine
end
