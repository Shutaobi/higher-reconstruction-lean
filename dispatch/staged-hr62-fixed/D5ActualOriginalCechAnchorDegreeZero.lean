import D5ActualOriginalCechAnchorDegreeZeroPresent
import D5ActualOriginalCechAnchorDegreeZeroAbsent

/-! The actual augmented degree-zero Čech identity on one original
test open contained in its designated original chart. The two
verified singleton cases use precisely the same (T), coefficient
sections, augmentation, and differential. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules) (V : (literalSixChartScheme K).Opens)
variable (a : Fin 6) (h : V ≤ nativeD5OriginalSixOrderedAtlas K a)

theorem nativeD5OriginalCechAnchor_degreeZero_apply
    (c : NativeD5OriginalCechSectionSlots K T V 0) (s : Intersection 6 0) :
    (nativeD5OriginalCechSectionAugmentation K T V (nativeD5OriginalCechAnchorH_zero K T V a h c) s :
      chartSections V (nativeD5OriginalCechCoefficientSheaf K T s.val)) +
      nativeD5OriginalCechAnchorH_positive K T V a h 0 (nativeD5OriginalCechSectionDifferential K T V 0 c) s =
    c s := by
  by_cases ha : a ∈ s.val
  · let Out := chartSections V (nativeD5OriginalCechCoefficientSheaf K T s.val)
    let z : Out := (nativeD5OriginalCechAugmentationLeg K T s.val).val.app
      (op V) (nativeD5OriginalCechAnchorH_zero K T V a h c)
    let w : Out := nativeD5OriginalCechAnchorH_positive K T V a h 0
      (nativeD5OriginalCechSectionDifferential K T V 0 c) s
    have aug : nativeD5OriginalCechSectionAugmentation K T V
        (nativeD5OriginalCechAnchorH_zero K T V a h c) s = z :=
      nativeD5OriginalCechSectionAugmentation_apply K T V (nativeD5OriginalCechAnchorH_zero K T V a h c) s
    have present : z + w = c s := nativeD5OriginalCechAnchor_degreeZero_presentBranch K T V a h c
      (nativeD5OriginalCechSectionDifferential K T V 0 c) s ha
    exact (congrArg (fun y : Out => y + w) aug).trans present
  · exact nativeD5OriginalCechAnchor_degreeZero_absentBranch K T V a h c s ha

theorem nativeD5OriginalCechAnchor_degreeZero :
    (nativeD5OriginalCechSectionAugmentation K T V).comp
        (nativeD5OriginalCechAnchorH_zero K T V a h) +
      (nativeD5OriginalCechAnchorH_positive K T V a h 0).comp
        (nativeD5OriginalCechSectionDifferential K T V 0) =
    (LinearMap.id : NativeD5OriginalCechSectionSlots K T V 0 →ₗ[chartRing V]
      NativeD5OriginalCechSectionSlots K T V 0) := by
  apply LinearMap.ext
  intro c
  funext s
  simpa only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, Pi.add_apply] using
    nativeD5OriginalCechAnchor_degreeZero_apply K T V a h c s

#print axioms nativeD5OriginalCechAnchor_degreeZero_apply
#print axioms nativeD5OriginalCechAnchor_degreeZero
end HigherReconstruction.D5ActualAffine
end
