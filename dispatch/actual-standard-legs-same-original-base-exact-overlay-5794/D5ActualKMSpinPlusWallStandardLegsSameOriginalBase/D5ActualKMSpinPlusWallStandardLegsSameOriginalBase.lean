import D5ActualKMSpinPlusWallStandardIntersection
import D5ActualKMSpinPlusWallSourceBase
import D5ActualOrdinaryReciprocalLineBase

/-! Compare both actual standard legs with the already fixed wall scalar
on the literal source. This comparison does not use the reverse source
identification or choose another contraction point. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMPrincipalRingScheme
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
open AlgebraicGeometry.Scheme.HROriginalKMTwoChartGlue
universe u
variable (K : Type u) [Field K]

theorem actualKMSpinPlusWallStandardLegs_same_original_base :
    (actualKMSpinPlusWallStandardLeft K ≫ nativeOrdinaryReciprocalLineToBase (ActualKMSpinPlusWallBase K) =
      includeChart (actualKMSpinPlusWallSourceLeft K) (actualKMSpinPlusWallSourceRight K) false ≫
        actualKMSpinPlusWallSourceToBase K) ∧
    (actualKMSpinPlusWallStandardRight K ≫ nativeOrdinaryReciprocalLineToBase (ActualKMSpinPlusWallBase K) =
      includeChart (actualKMSpinPlusWallSourceLeft K) (actualKMSpinPlusWallSourceRight K) true ≫
        actualKMSpinPlusWallSourceToBase K) := by
  constructor
  · calc
      _ = exactSpecMap (actualKMSpinPlusWallUConstantMap K) := by
        rw [actualKMSpinPlusWallStandardLeft, Category.assoc, nativeOrdinaryReciprocalLineToBase_left]
        simp only [nativeOrdinaryLineAffineToBase, actualKMSpinPlusWallUConstantMap,
          exactPrincipalSpec, exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      _ = _ := (actualKMSpinPlusWallSourceToBase_left K).symm
  · calc
      _ = exactSpecMap (Polynomial.C : ActualKMSpinPlusWallBase K →+* Polynomial (ActualKMSpinPlusWallBase K)) := by
        change nativeOrdinaryReciprocalLineIncl (ActualKMSpinPlusWallBase K) true ≫
          nativeOrdinaryReciprocalLineToBase (ActualKMSpinPlusWallBase K) =
            nativeOrdinaryLineAffineToBase (ActualKMSpinPlusWallBase K)
        exact nativeOrdinaryReciprocalLineToBase_right (ActualKMSpinPlusWallBase K)
      _ = _ := (actualKMSpinPlusWallSourceToBase_right K).symm

#print axioms actualKMSpinPlusWallStandardLegs_same_original_base
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
