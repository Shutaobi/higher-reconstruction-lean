import D5ActualKMSpinPlusWallStandardToOriginal
import D5ActualKMSpinPlusWallWireAffineContractions
import D5ActualOrdinaryReciprocalLineBase

/-! The whole actual spin-plus projective line is contracted to its
same original marked Wire point. This uses the genuine two-open source
cover, not a comparison of the point labels alone. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMPrincipalRingScheme HROriginalKMNamedSixFaithfulTarget
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
open AlgebraicGeometry.Scheme.HROriginalKMTwoChartGlue
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem actualKMSpinPlusWallStandardLeft_scalar :
    actualKMSpinPlusWallStandardLeft K ≫ nativeOrdinaryReciprocalLineToBase (ActualKMSpinPlusWallBase K) =
      exactSpecMap (actualKMSpinPlusWallUConstantMap K) := by
  rw [actualKMSpinPlusWallStandardLeft, Category.assoc, nativeOrdinaryReciprocalLineToBase_left]
  simp only [nativeOrdinaryLineAffineToBase, actualKMSpinPlusWallUConstantMap, exactPrincipalSpec,
    exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

theorem actualKMSpinPlusWallStandardRight_scalar :
    actualKMSpinPlusWallStandardRight K ≫ nativeOrdinaryReciprocalLineToBase (ActualKMSpinPlusWallBase K) =
      exactSpecMap (Polynomial.C : ActualKMSpinPlusWallBase K →+* Polynomial (ActualKMSpinPlusWallBase K)) :=
  nativeOrdinaryReciprocalLineToBase_right (ActualKMSpinPlusWallBase K)

theorem actualKMSpinPlusWallStandardToOriginal_wire :
    actualKMSpinPlusWallStandardToOriginal K ≫ originalSixWireProjection K =
      nativeOrdinaryReciprocalLineToBase (ActualKMSpinPlusWallBase K) ≫ actualKMSpinPlusWallPointToWire K := by
  apply (actualTwoOpenCover (actualKMSpinPlusWallStandardLeft K) (actualKMSpinPlusWallStandardRight K)
    (actualKMSpinPlusWallStandard_covers K)).hom_ext
  intro b
  cases b with
  | false =>
    change actualKMSpinPlusWallStandardLeft K ≫ (actualKMSpinPlusWallStandardToOriginal K ≫ originalSixWireProjection K) =
      actualKMSpinPlusWallStandardLeft K ≫ (nativeOrdinaryReciprocalLineToBase (ActualKMSpinPlusWallBase K) ≫ actualKMSpinPlusWallPointToWire K)
    rw [← Category.assoc, actualKMSpinPlusWallStandardToOriginal_left, actualKMSpinPlusWallUHalf_wire,
      ← Category.assoc, actualKMSpinPlusWallStandardLeft_scalar]
  | true =>
    change actualKMSpinPlusWallStandardRight K ≫ (actualKMSpinPlusWallStandardToOriginal K ≫ originalSixWireProjection K) =
      actualKMSpinPlusWallStandardRight K ≫ (nativeOrdinaryReciprocalLineToBase (ActualKMSpinPlusWallBase K) ≫ actualKMSpinPlusWallPointToWire K)
    rw [← Category.assoc, actualKMSpinPlusWallStandardToOriginal_right, actualKMSpinPlusWallVHalf_wire,
      ← Category.assoc, actualKMSpinPlusWallStandardRight_scalar]

#print axioms actualKMSpinPlusWallStandardLeft_scalar
#print axioms actualKMSpinPlusWallStandardRight_scalar
#print axioms actualKMSpinPlusWallStandardToOriginal_wire
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
