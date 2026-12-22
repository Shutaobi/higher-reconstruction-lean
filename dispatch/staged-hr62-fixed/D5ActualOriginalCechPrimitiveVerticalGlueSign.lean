import D5ActualOriginalCechPrimitiveVerticalGlue

/-! The literal two-component sign read used in the 08C1 class
formula. This is an equality on the actual ordinary section
products, not a new total complex or an RΓ definition. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K]
variable {E I₀ I₁ : (literalSixChartScheme K).Modules}
variable (V : (literalSixChartScheme K).Opens)

theorem nativeD5OriginalCechPrimitiveVerticalGlue_sign
    (j : E ⟶ I₀) (d : I₀ ⟶ I₁)
    (c : NativeD5OriginalCechSectionSlots K E V 1)
    (b : NativeD5OriginalCechSectionSlots K I₀ V 0)
    (g : chartSections V I₁)
    (hb : nativeD5OriginalCechSectionDifferential K I₀ V 0 b =
      nativeD5OriginalCechCochainsOnMorphism K j V 1 c)
    (hg : nativeD5OriginalCechSectionAugmentation K I₁ V g =
      nativeD5OriginalCechCochainsOnMorphism K d V 0 b) :
    ((nativeD5OriginalCechCochainsOnMorphism K j V 1 c),
      (0 : NativeD5OriginalCechSectionSlots K I₁ V 0)) -
        (nativeD5OriginalCechSectionDifferential K I₀ V 0 b,
          nativeD5OriginalCechCochainsOnMorphism K d V 0 b) =
       ((0 : NativeD5OriginalCechSectionSlots K I₀ V 1),
         nativeD5OriginalCechSectionAugmentation K I₁ V (-g)) := by
  apply Prod.ext
  · change nativeD5OriginalCechCochainsOnMorphism K j V 1 c -
      nativeD5OriginalCechSectionDifferential K I₀ V 0 b = 0
    rw [hb, sub_self]
  · change (0 : NativeD5OriginalCechSectionSlots K I₁ V 0) -
      nativeD5OriginalCechCochainsOnMorphism K d V 0 b =
        nativeD5OriginalCechSectionAugmentation K I₁ V (-g)
    rw [← hg, zero_sub, map_neg]

#print axioms nativeD5OriginalCechPrimitiveVerticalGlue_sign
end HigherReconstruction.D5ActualAffine
end
