import D5ActualOriginalCechAnchorPositivePresent
import D5ActualOriginalCechAnchorPositiveAbsent

/-! The positive-degree fixed-open identity for the actual original
Čech maps: on an anchored V, both cases of an output support give
the same cochain coordinate. No global cohomology statement. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules) (V : (literalSixChartScheme K).Opens)
variable (a : Fin 6) (h : V ≤ nativeD5OriginalSixOrderedAtlas K a)

theorem nativeD5OriginalCechAnchor_positive_apply
    (n : ℕ) (c : NativeD5OriginalCechSectionSlots K T V (n + 1)) (s : Intersection 6 (n + 1)) :
    let Out := chartSections V (nativeD5OriginalCechCoefficientSheaf K T s.val)
    let L : Out := nativeD5OriginalCechSectionDifferential K T V n
      (nativeD5OriginalCechAnchorH_positive K T V a h n c) s
    let R : Out := nativeD5OriginalCechAnchorH_positive K T V a h (n + 1)
      (nativeD5OriginalCechSectionDifferential K T V (n + 1) c) s
    L + R = c s := by
  by_cases ha : a ∈ s.val
  · exact nativeD5OriginalCechAnchor_positive_present K T V a h s ha c
  · exact nativeD5OriginalCechAnchor_positive_absent K T V a h s ha c

theorem nativeD5OriginalCechAnchor_positive (n : ℕ) :
    (nativeD5OriginalCechSectionDifferential K T V n).comp
        (nativeD5OriginalCechAnchorH_positive K T V a h n) +
      (nativeD5OriginalCechAnchorH_positive K T V a h (n + 1)).comp
        (nativeD5OriginalCechSectionDifferential K T V (n + 1)) =
    (LinearMap.id : NativeD5OriginalCechSectionSlots K T V (n + 1) →ₗ[chartRing V]
      NativeD5OriginalCechSectionSlots K T V (n + 1)) := by
  apply LinearMap.ext
  intro c
  funext s
  simpa only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, Pi.add_apply] using
    nativeD5OriginalCechAnchor_positive_apply K T V a h n c s

#print axioms nativeD5OriginalCechAnchor_positive_apply
#print axioms nativeD5OriginalCechAnchor_positive
end HigherReconstruction.D5ActualAffine
end
