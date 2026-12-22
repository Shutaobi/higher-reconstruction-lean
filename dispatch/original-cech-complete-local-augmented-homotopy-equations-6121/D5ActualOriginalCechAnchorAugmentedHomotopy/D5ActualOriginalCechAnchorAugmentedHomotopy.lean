import D5ActualOriginalCechAnchorAugmentedMinusOne
import D5ActualOriginalCechAnchorDegreeZero
import D5ActualOriginalCechAnchorPositive

/-! The augmented contracting-homotopy identities on the actual
fixed-open original sections, from degree -1 through all positive
degrees. The maps here are the fixed augmentation, differential,
and anchor operators; this is not a sheaf-level or derived claim. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules) (V : (literalSixChartScheme K).Opens)
variable (a : Fin 6) (h : V ≤ nativeD5OriginalSixOrderedAtlas K a)

structure NativeD5OriginalCechAnchorAugmentedHomotopy : Prop where
  degreeMinusOne :
    (nativeD5OriginalCechAnchorH_zero K T V a h).comp (nativeD5OriginalCechSectionAugmentation K T V) =
      (LinearMap.id : chartSections V T →ₗ[chartRing V] chartSections V T)
  degreeZero :
    (nativeD5OriginalCechSectionAugmentation K T V).comp
        (nativeD5OriginalCechAnchorH_zero K T V a h) +
      (nativeD5OriginalCechAnchorH_positive K T V a h 0).comp
        (nativeD5OriginalCechSectionDifferential K T V 0) =
      (LinearMap.id : NativeD5OriginalCechSectionSlots K T V 0 →ₗ[chartRing V]
        NativeD5OriginalCechSectionSlots K T V 0)
  positive (n : ℕ) :
    (nativeD5OriginalCechSectionDifferential K T V n).comp
        (nativeD5OriginalCechAnchorH_positive K T V a h n) +
      (nativeD5OriginalCechAnchorH_positive K T V a h (n + 1)).comp
        (nativeD5OriginalCechSectionDifferential K T V (n + 1)) =
      (LinearMap.id : NativeD5OriginalCechSectionSlots K T V (n + 1) →ₗ[chartRing V]
        NativeD5OriginalCechSectionSlots K T V (n + 1))

theorem nativeD5OriginalCechAnchor_augmentedHomotopy :
    NativeD5OriginalCechAnchorAugmentedHomotopy K T V a h where
  degreeMinusOne := nativeD5OriginalCechAnchor_augmentedMinusOne K T V a h
  degreeZero := nativeD5OriginalCechAnchor_degreeZero K T V a h
  positive := nativeD5OriginalCechAnchor_positive K T V a h

#print axioms nativeD5OriginalCechAnchor_augmentedHomotopy
end HigherReconstruction.D5ActualAffine
end
