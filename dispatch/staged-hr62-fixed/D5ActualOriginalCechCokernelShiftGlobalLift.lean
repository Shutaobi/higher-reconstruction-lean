import D5ActualOriginalCechSectionCoefficientMorphismLaws
import D5ActualOriginalCechSectionAugmentationZero

/-! Adding the image of an actual global lift to the same cokernel
section can be lifted by adding its augmentation. The original signed
degree-zero differential, hence the degree-one witness, is unchanged. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue

universe u
variable (K : Type u) [Field K] [CharZero K]
variable {E I : (literalSixChartScheme K).Modules}
variable (V : (literalSixChartScheme K).Opens)

theorem nativeD5OriginalCechCokernelSingletonLifts_shiftGlobal
    (j : E ⟶ I) (z : chartSections V (cokernel j)) (x : chartSections V I)
    (b : NativeD5OriginalCechSectionSlots K I V 0)
    (hb : nativeD5OriginalCechCochainsOnMorphism K (cokernel.π j) V 0 b =
      nativeD5OriginalCechSectionAugmentation K (cokernel j) V z) :
    let b' := b + nativeD5OriginalCechSectionAugmentation K I V x
    let y : chartSections V (cokernel j) := (cokernel.π j).val.app (op V) x
    nativeD5OriginalCechCochainsOnMorphism K (cokernel.π j) V 0 b' =
        nativeD5OriginalCechSectionAugmentation K (cokernel j) V (z + y) ∧
      nativeD5OriginalCechSectionDifferential K I V 0 b' =
        nativeD5OriginalCechSectionDifferential K I V 0 b := by
  dsimp only
  constructor
  · rw [map_add, hb, nativeD5OriginalCechCochainsOnMorphism_augmentation, map_add]
  · have hx : nativeD5OriginalCechSectionDifferential K I V 0
        (nativeD5OriginalCechSectionAugmentation K I V x) = 0 :=
      LinearMap.congr_fun (nativeD5OriginalCechSectionDifferential_comp_augmentation_zero K I V) x
    rw [map_add, hx, add_zero]

#print axioms nativeD5OriginalCechCokernelSingletonLifts_shiftGlobal
end HigherReconstruction.D5ActualAffine
end
