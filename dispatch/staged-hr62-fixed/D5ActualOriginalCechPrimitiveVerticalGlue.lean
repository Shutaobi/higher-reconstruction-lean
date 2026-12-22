import D5ActualOriginalCechSectionCoefficientMorphismLaws
import D5ActualOriginalCechAugmentationAllOpenCycles

/-! The local primitive in the standard named comparison yields an
actual unique glued section on the original cover. The primitive is
an explicit input, not a claim of injectivity or global vanishing. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K]
variable {E I₀ I₁ I₂ : (literalSixChartScheme K).Modules}
variable (V : (literalSixChartScheme K).Opens)

theorem nativeD5OriginalCechPrimitiveVerticalGlue
    (j : E ⟶ I₀) (d : I₀ ⟶ I₁) (h : j ≫ d = 0)
    (c : NativeD5OriginalCechSectionSlots K E V 1)
    (b : NativeD5OriginalCechSectionSlots K I₀ V 0)
    (hb : nativeD5OriginalCechSectionDifferential K I₀ V 0 b =
      nativeD5OriginalCechCochainsOnMorphism K j V 1 c) :
    ∃! g : chartSections V I₁, nativeD5OriginalCechSectionAugmentation K I₁ V g =
      nativeD5OriginalCechCochainsOnMorphism K d V 0 b := by
  refine nativeD5OriginalCechSectionAugmentation_preimageUnique K I₁ V
    (nativeD5OriginalCechCochainsOnMorphism K d V 0 b) ?_
  calc
    _ = nativeD5OriginalCechCochainsOnMorphism K d V 1
        (nativeD5OriginalCechSectionDifferential K I₀ V 0 b) :=
      (nativeD5OriginalCechCochainsOnMorphism_differential K d V 0 b).symm
    _ = nativeD5OriginalCechCochainsOnMorphism K d V 1
        (nativeD5OriginalCechCochainsOnMorphism K j V 1 c) :=
      congrArg (fun x : NativeD5OriginalCechSectionSlots K I₀ V 1 =>
        nativeD5OriginalCechCochainsOnMorphism K d V 1 x) hb
    _ = nativeD5OriginalCechCochainsOnMorphism K (j ≫ d) V 1 c :=
      (nativeD5OriginalCechCochainsOnMorphism_comp K V j d 1 c).symm
    _ = 0 := (congrArg (fun f : E ⟶ I₁ =>
        nativeD5OriginalCechCochainsOnMorphism K f V 1 c) h).trans
      (nativeD5OriginalCechCochainsOnMorphism_zero K V 1 c)

theorem nativeD5OriginalCechPrimitiveVerticalGlue_closed
    (d : I₀ ⟶ I₁) (d' : I₁ ⟶ I₂) (h : d ≫ d' = 0)
    (b : NativeD5OriginalCechSectionSlots K I₀ V 0)
    (g : chartSections V I₁)
    (hg : nativeD5OriginalCechSectionAugmentation K I₁ V g =
      nativeD5OriginalCechCochainsOnMorphism K d V 0 b) :
    (d'.val.app (op V) g : chartSections V I₂) = 0 := by
  apply nativeD5OriginalCechSectionAugmentation_injective K I₂ V
  calc
    _ = nativeD5OriginalCechCochainsOnMorphism K d' V 0
        (nativeD5OriginalCechSectionAugmentation K I₁ V g) :=
      (nativeD5OriginalCechCochainsOnMorphism_augmentation K V d' g).symm
    _ = nativeD5OriginalCechCochainsOnMorphism K d' V 0
        (nativeD5OriginalCechCochainsOnMorphism K d V 0 b) :=
      congrArg (fun x : NativeD5OriginalCechSectionSlots K I₁ V 0 =>
        nativeD5OriginalCechCochainsOnMorphism K d' V 0 x) hg
    _ = nativeD5OriginalCechCochainsOnMorphism K (d ≫ d') V 0 b :=
      (nativeD5OriginalCechCochainsOnMorphism_comp K V d d' 0 b).symm
    _ = 0 := (congrArg (fun f : I₀ ⟶ I₂ =>
        nativeD5OriginalCechCochainsOnMorphism K f V 0 b) h).trans
      (nativeD5OriginalCechCochainsOnMorphism_zero K V 0 b)
    _ = nativeD5OriginalCechSectionAugmentation K I₂ V 0 :=
      (map_zero (nativeD5OriginalCechSectionAugmentation K I₂ V)).symm

#print axioms nativeD5OriginalCechPrimitiveVerticalGlue
#print axioms nativeD5OriginalCechPrimitiveVerticalGlue_closed
end HigherReconstruction.D5ActualAffine
end
