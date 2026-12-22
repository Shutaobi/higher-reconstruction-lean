import D5ActualOriginalCechAnchoredSectionLifts
import D5ActualOriginalCechSectionDifferentialSquare
import D5ActualOriginalCechSectionAugmentationZero

/-! On a test open contained in its actual original chart,
the augmented sequence is exact on the original sections:
the checked chain equations give range in kernel, and the
checked local lifts give kernel in range. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules) (V : (literalSixChartScheme K).Opens)
variable (a : Fin 6) (h : V ≤ nativeD5OriginalSixOrderedAtlas K a)

theorem nativeD5OriginalCechAnchored_degreeZero_range_eq_ker :
    LinearMap.range (nativeD5OriginalCechSectionAugmentation K T V) =
      LinearMap.ker (nativeD5OriginalCechSectionDifferential K T V 0) := by
  apply Submodule.ext
  intro c
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨x, rfl⟩
    exact DFunLike.congr_fun (nativeD5OriginalCechSectionDifferential_comp_augmentation_zero K T V) x
  · intro hc
    exact ⟨nativeD5OriginalCechAnchorH_zero K T V a h c,
      nativeD5OriginalCechAnchored_degreeZero_lift K T V a h c hc⟩

theorem nativeD5OriginalCechAnchored_positive_range_eq_ker (n : ℕ) :
    LinearMap.range (nativeD5OriginalCechSectionDifferential K T V n) =
      LinearMap.ker (nativeD5OriginalCechSectionDifferential K T V (n + 1)) := by
  apply Submodule.ext
  intro c
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨x, rfl⟩
    exact DFunLike.congr_fun (nativeD5OriginalCechSectionDifferential_square K T V n) x
  · intro hc
    exact ⟨nativeD5OriginalCechAnchorH_positive K T V a h n c,
      nativeD5OriginalCechAnchored_positive_lift K T V a h n c hc⟩

#print axioms nativeD5OriginalCechAnchored_degreeZero_range_eq_ker
#print axioms nativeD5OriginalCechAnchored_positive_range_eq_ker
end HigherReconstruction.D5ActualAffine
end
