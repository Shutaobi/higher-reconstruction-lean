import D5ActualOriginalCechPrimitiveDifferenceCokernelImage
import D5ActualOriginalCechPrimitiveShiftBoundary
import D5ActualModuleSectionsCokernelVerticalClass

/-! In the actual original signed complex, both changing the primitive
and changing the cocycle by a boundary leave the negative vertical
column class unchanged. The vertical column still consists only of
the supplied actual module-sheaf arrows. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue

universe u
variable (K : Type u) [Field K] [CharZero K]
variable {E I₀ I₁ I₂ : (literalSixChartScheme K).Modules}
variable (V : (literalSixChartScheme K).Opens)

theorem nativeD5OriginalCechPrimitiveVerticalClass_eq_of_boundary
    (j : E ⟶ I₀) (m : cokernel j ⟶ I₁) (d₁ : I₁ ⟶ I₂)
    (h : (cokernel.π j ≫ m) ≫ d₁ = 0)
    (c : NativeD5OriginalCechSectionSlots K E V 1)
    (a : NativeD5OriginalCechSectionSlots K E V 0)
    (b b' : NativeD5OriginalCechSectionSlots K I₀ V 0)
    (z z' : chartSections V (cokernel j))
    (hb : nativeD5OriginalCechSectionDifferential K I₀ V 0 b =
      nativeD5OriginalCechCochainsOnMorphism K j V 1 c)
    (hb' : nativeD5OriginalCechSectionDifferential K I₀ V 0 b' =
      nativeD5OriginalCechCochainsOnMorphism K j V 1
        (c + nativeD5OriginalCechSectionDifferential K E V 0 a))
    (hz : nativeD5OriginalCechSectionAugmentation K (cokernel j) V z =
      nativeD5OriginalCechCochainsOnMorphism K (cokernel.π j) V 0 b)
    (hz' : nativeD5OriginalCechSectionAugmentation K (cokernel j) V z' =
      nativeD5OriginalCechCochainsOnMorphism K (cokernel.π j) V 0 b') :
    nativeActualModuleSectionsVerticalClass (op V) (cokernel.π j ≫ m) d₁ h
        (nativeActualModuleSectionsCokernelVerticalNegativeCycle (op V) j m d₁ h z) =
      nativeActualModuleSectionsVerticalClass (op V) (cokernel.π j ≫ m) d₁ h
        (nativeActualModuleSectionsCokernelVerticalNegativeCycle (op V) j m d₁ h z') := by
  let c₀ := c + nativeD5OriginalCechSectionDifferential K E V 0 a
  let b₀ := b + nativeD5OriginalCechCochainsOnMorphism K j V 0 a
  obtain ⟨hb₀, hq₀⟩ := nativeD5OriginalCechPrimitive_shiftByBoundary K j V c a b hb
  have hz₀ : nativeD5OriginalCechSectionAugmentation K (cokernel j) V z =
      nativeD5OriginalCechCochainsOnMorphism K (cokernel.π j) V 0 b₀ := hz.trans hq₀.symm
  obtain ⟨x, hx, _⟩ :=
    nativeD5OriginalCechPrimitiveDifference_cokernelImage K j V c₀ b₀ b' z z' hb₀ hb' hz₀ hz'
  exact nativeActualModuleSectionsCokernelVerticalNegativeClass_eq_of_image (op V) j m d₁ h z z' x hx.2

#print axioms nativeD5OriginalCechPrimitiveVerticalClass_eq_of_boundary
end HigherReconstruction.D5ActualAffine
end
