import D5ActualOriginalCechPrimitiveDifferenceGlobal
import D5ActualOriginalCechSectionCoefficientMorphismLaws
import D5ActualOriginalCechAugmentationSectionInjective

/-! The true global quotient section obtained from a primitive is
independent modulo the image of actual global sections of I. All
maps and witnesses here are on the original six-open complex. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue

universe u
variable (K : Type u) [Field K] [CharZero K]
variable {E I : (literalSixChartScheme K).Modules} (j : E ⟶ I)
variable (V : (literalSixChartScheme K).Opens)

theorem nativeD5OriginalCechPrimitiveDifference_cokernelImage
    (c : NativeD5OriginalCechSectionSlots K E V 1)
    (b b' : NativeD5OriginalCechSectionSlots K I V 0)
    (z z' : chartSections V (cokernel j))
    (hb : nativeD5OriginalCechSectionDifferential K I V 0 b =
      nativeD5OriginalCechCochainsOnMorphism K j V 1 c)
    (hb' : nativeD5OriginalCechSectionDifferential K I V 0 b' =
      nativeD5OriginalCechCochainsOnMorphism K j V 1 c)
    (hz : nativeD5OriginalCechSectionAugmentation K (cokernel j) V z =
      nativeD5OriginalCechCochainsOnMorphism K (cokernel.π j) V 0 b)
    (hz' : nativeD5OriginalCechSectionAugmentation K (cokernel j) V z' =
      nativeD5OriginalCechCochainsOnMorphism K (cokernel.π j) V 0 b') :
    ∃! x : chartSections V I,
      nativeD5OriginalCechSectionAugmentation K I V x = b - b' ∧
        (cokernel.π j).val.app (op V) x = z - z' := by
  obtain ⟨x, hx, huniq⟩ := nativeD5OriginalCechPrimitiveDifference_global K j V c b b' hb hb'
  let q := cokernel.π j
  have he : q.val.app (op V) x = z - z' := by
    apply nativeD5OriginalCechSectionAugmentation_injective K (cokernel j) V
    calc
      _ = nativeD5OriginalCechCochainsOnMorphism K q V 0
          (nativeD5OriginalCechSectionAugmentation K I V x) :=
        (nativeD5OriginalCechCochainsOnMorphism_augmentation K V q x).symm
      _ = nativeD5OriginalCechCochainsOnMorphism K q V 0 (b - b') :=
        congrArg (nativeD5OriginalCechCochainsOnMorphism K q V 0) hx
      _ = _ := by rw [map_sub, ← hz, ← hz', map_sub]
  exact ⟨x, ⟨hx, he⟩, fun y hy => huniq y hy.1⟩

#print axioms nativeD5OriginalCechPrimitiveDifference_cokernelImage
end HigherReconstruction.D5ActualAffine
end
