import D5ActualOriginalCechSectionCoefficientMorphismLaws

/-! Changing an original degree-one cocycle by an actual coboundary
changes its primitive by the image of that degree-zero cochain. The
literal quotient singleton reads are unchanged. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue

universe u
variable (K : Type u) [Field K] [CharZero K]
variable {E I : (literalSixChartScheme K).Modules} (j : E ⟶ I)
variable (V : (literalSixChartScheme K).Opens)

theorem nativeD5OriginalCechPrimitive_shiftByBoundary
    (c : NativeD5OriginalCechSectionSlots K E V 1)
    (a : NativeD5OriginalCechSectionSlots K E V 0)
    (b : NativeD5OriginalCechSectionSlots K I V 0)
    (hb : nativeD5OriginalCechSectionDifferential K I V 0 b =
      nativeD5OriginalCechCochainsOnMorphism K j V 1 c) :
    let b' := b + nativeD5OriginalCechCochainsOnMorphism K j V 0 a
    let c' := c + nativeD5OriginalCechSectionDifferential K E V 0 a
    nativeD5OriginalCechSectionDifferential K I V 0 b' =
        nativeD5OriginalCechCochainsOnMorphism K j V 1 c' ∧
      nativeD5OriginalCechCochainsOnMorphism K (cokernel.π j) V 0 b' =
        nativeD5OriginalCechCochainsOnMorphism K (cokernel.π j) V 0 b := by
  dsimp only
  constructor
  · rw [map_add, map_add, hb, nativeD5OriginalCechCochainsOnMorphism_differential K j V 0 a]
  · rw [map_add, ← nativeD5OriginalCechCochainsOnMorphism_comp K V j (cokernel.π j) 0 a,
      cokernel.condition, nativeD5OriginalCechCochainsOnMorphism_zero, add_zero]

#print axioms nativeD5OriginalCechPrimitive_shiftByBoundary
end HigherReconstruction.D5ActualAffine
end
