import D5ActualOriginalCechAugmentationAllOpenCycles
import D5ActualOriginalCechSectionCoefficientMorphism

/-! Two primitives for the same original closed input differ by the
augmentation of a unique actual section of the coefficient module.
This uses the original six-cover equalizer, not a splitting assumption. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue

universe u
variable (K : Type u) [Field K] [CharZero K]
variable {E I : (literalSixChartScheme K).Modules} (j : E ⟶ I)
variable (V : (literalSixChartScheme K).Opens)

theorem nativeD5OriginalCechPrimitiveDifference_global
    (c : NativeD5OriginalCechSectionSlots K E V 1)
    (b b' : NativeD5OriginalCechSectionSlots K I V 0)
    (hb : nativeD5OriginalCechSectionDifferential K I V 0 b =
      nativeD5OriginalCechCochainsOnMorphism K j V 1 c)
    (hb' : nativeD5OriginalCechSectionDifferential K I V 0 b' =
      nativeD5OriginalCechCochainsOnMorphism K j V 1 c) :
    ∃! x : chartSections V I, nativeD5OriginalCechSectionAugmentation K I V x = b - b' :=
  nativeD5OriginalCechSectionAugmentation_preimageUnique K I V (b - b') (by
    rw [map_sub, hb, hb', sub_self])

#print axioms nativeD5OriginalCechPrimitiveDifference_global
end HigherReconstruction.D5ActualAffine
end
