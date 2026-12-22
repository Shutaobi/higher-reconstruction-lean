import D5ActualOriginalCechCokernelVerticalRead
import D5ActualOriginalCechPrimitiveVerticalGlueSign

/-! Read the total-degree-one sign on the actual original slots using
the same glued section in the literal cokernel of j. No cohomology is defined. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue

universe u
variable (K : Type u) [Field K] [CharZero K]
variable {E I J : (literalSixChartScheme K).Modules}
variable (V : (literalSixChartScheme K).Opens)

theorem nativeD5OriginalCechCokernelSingletonLifts_verticalSign
    (j : E ⟶ I) (m : cokernel j ⟶ J)
    (c : NativeD5OriginalCechSectionSlots K E V 1)
    (b : NativeD5OriginalCechSectionSlots K I V 0)
    (z : chartSections V (cokernel j))
    (hc : nativeD5OriginalCechCochainsOnMorphism K j V 1 c =
      nativeD5OriginalCechSectionDifferential K I V 0 b)
    (hz : nativeD5OriginalCechCochainsOnMorphism K (cokernel.π j) V 0 b =
      nativeD5OriginalCechSectionAugmentation K (cokernel j) V z) :
    ((nativeD5OriginalCechCochainsOnMorphism K j V 1 c,
      (0 : NativeD5OriginalCechSectionSlots K J V 0)) -
      (nativeD5OriginalCechSectionDifferential K I V 0 b,
        nativeD5OriginalCechCochainsOnMorphism K (cokernel.π j ≫ m) V 0 b)) =
      ((0 : NativeD5OriginalCechSectionSlots K I V 1),
       nativeD5OriginalCechSectionAugmentation K J V (-(m.val.app (op V) z))) :=
  nativeD5OriginalCechPrimitiveVerticalGlue_sign K V j (cokernel.π j ≫ m)
    c b (m.val.app (op V) z) hc.symm
    (nativeD5OriginalCechCokernelSingletonLifts_verticalRead K V j m z b hz).symm

#print axioms nativeD5OriginalCechCokernelSingletonLifts_verticalSign
end HigherReconstruction.D5ActualAffine
end
