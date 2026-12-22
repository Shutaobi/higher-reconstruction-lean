import D5ActualOriginalCechSectionCoefficientMorphismLaws

/-! If an injective cochain differential is given as the actual
cokernel projection followed by its next map, the vertical singleton
reads of the local lifts recover that actual global quotient section.
No injective resolution or derived comparison is postulated here. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue

universe u
variable (K : Type u) [Field K] [CharZero K]
variable {E I J : (literalSixChartScheme K).Modules}
variable (V : (literalSixChartScheme K).Opens)

theorem nativeD5OriginalCechCokernelSingletonLifts_verticalRead
    (j : E ⟶ I) (m : cokernel j ⟶ J)
    (z : chartSections V (cokernel j))
    (b : NativeD5OriginalCechSectionSlots K I V 0)
    (hb : nativeD5OriginalCechCochainsOnMorphism K (cokernel.π j) V 0 b =
      nativeD5OriginalCechSectionAugmentation K (cokernel j) V z) :
    nativeD5OriginalCechCochainsOnMorphism K (cokernel.π j ≫ m) V 0 b =
      nativeD5OriginalCechSectionAugmentation K J V (m.val.app (op V) z) := by
  calc
    _ = nativeD5OriginalCechCochainsOnMorphism K m V 0
          (nativeD5OriginalCechCochainsOnMorphism K (cokernel.π j) V 0 b) :=
      nativeD5OriginalCechCochainsOnMorphism_comp K V (cokernel.π j) m 0 b
    _ = nativeD5OriginalCechCochainsOnMorphism K m V 0
          (nativeD5OriginalCechSectionAugmentation K (cokernel j) V z) :=
      congrArg (nativeD5OriginalCechCochainsOnMorphism K m V 0) hb
    _ = _ := nativeD5OriginalCechCochainsOnMorphism_augmentation K V m z

#print axioms nativeD5OriginalCechCokernelSingletonLifts_verticalRead
end HigherReconstruction.D5ActualAffine
end
