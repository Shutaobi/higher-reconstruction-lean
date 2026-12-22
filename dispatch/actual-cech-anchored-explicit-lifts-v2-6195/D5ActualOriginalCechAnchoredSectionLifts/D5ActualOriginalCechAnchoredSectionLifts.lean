import D5ActualOriginalCechAnchorAugmentedHomotopy

/-! The exact local lifting consequences of the verified original
augmented homotopy on V inside its anchor chart. A closed actual
section is lifted by the same H, and the actual augmentation is
injective there. No assertion about unanchored sections is made. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules) (V : (literalSixChartScheme K).Opens)
variable (a : Fin 6) (h : V ≤ nativeD5OriginalSixOrderedAtlas K a)

include a h in
theorem nativeD5OriginalCechAnchored_augmentation_injective :
    Function.Injective (nativeD5OriginalCechSectionAugmentation K T V) := by
  intro x y e
  let H := nativeD5OriginalCechAnchorH_zero K T V a h
  have id := (nativeD5OriginalCechAnchor_augmentedHomotopy K T V a h).degreeMinusOne
  have hx : H (nativeD5OriginalCechSectionAugmentation K T V x) = x := DFunLike.congr_fun id x
  have hy : H (nativeD5OriginalCechSectionAugmentation K T V y) = y := DFunLike.congr_fun id y
  exact hx.symm.trans ((congrArg (fun z : NativeD5OriginalCechSectionSlots K T V 0 => H z) e).trans hy)

theorem nativeD5OriginalCechAnchored_degreeZero_lift
    (c : NativeD5OriginalCechSectionSlots K T V 0)
    (closed : nativeD5OriginalCechSectionDifferential K T V 0 c = 0) :
    nativeD5OriginalCechSectionAugmentation K T V (nativeD5OriginalCechAnchorH_zero K T V a h c) = c := by
  have id := (nativeD5OriginalCechAnchor_augmentedHomotopy K T V a h).degreeZero
  have read :
      nativeD5OriginalCechSectionAugmentation K T V (nativeD5OriginalCechAnchorH_zero K T V a h c) +
        nativeD5OriginalCechAnchorH_positive K T V a h 0
          (nativeD5OriginalCechSectionDifferential K T V 0 c) = c :=
    DFunLike.congr_fun id c
  simpa only [closed, map_zero, add_zero] using read

theorem nativeD5OriginalCechAnchored_positive_lift (n : ℕ)
    (c : NativeD5OriginalCechSectionSlots K T V (n + 1))
    (closed : nativeD5OriginalCechSectionDifferential K T V (n + 1) c = 0) :
    nativeD5OriginalCechSectionDifferential K T V n (nativeD5OriginalCechAnchorH_positive K T V a h n c) = c := by
  have id := (nativeD5OriginalCechAnchor_augmentedHomotopy K T V a h).positive n
  have read :
      nativeD5OriginalCechSectionDifferential K T V n (nativeD5OriginalCechAnchorH_positive K T V a h n c) +
        nativeD5OriginalCechAnchorH_positive K T V a h (n + 1)
          (nativeD5OriginalCechSectionDifferential K T V (n + 1) c) = c :=
    DFunLike.congr_fun id c
  simpa only [closed, map_zero, add_zero] using read

#print axioms nativeD5OriginalCechAnchored_augmentation_injective
#print axioms nativeD5OriginalCechAnchored_degreeZero_lift
#print axioms nativeD5OriginalCechAnchored_positive_lift
end HigherReconstruction.D5ActualAffine
end
