import D5ActualIndependentOldZeroCartanScheme
import HROriginalKMIndependentOldRawWireOverPolynomial
import HROriginalKMRawAmbientFiveFactorGlobal
import HROriginalKMMarkedP1StandardCartesian

/-! The five original projective projections on the algebraic Cartan-zero
model with the actual zero-Cartan base fixed. These are maps to the
native standard line over the original zero-Cartan Wire ring. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalKMOriginalRawAmbientOverPolynomial
open HROriginalRawAmbientFiveFactor HROriginalKMMarkedP1 HROriginalKMPrincipalRingScheme
universe u
variable (K : Type u) [Field K] [CharZero K]

def originalOldZeroPolynomialScalar : HROriginalWireBase.Raw K →+* OriginalWireZeroCartanRing K :=
  (originalWireZeroCartanQuotient K).comp (Ideal.Quotient.mk (HROriginalWireBase.EquationIdeal K))

theorem originalOldZeroRawFactor_over_polynomial (j : Option (Fin 4)) :
    (independentOldZeroCartanToOld K ≫ independentOldRawInAmbient K ≫ rawAmbientToLine K j) ≫
      lineToBase (HROriginalWireBase.Raw K) =
    independentOldZeroCartanToBase K ≫ exactSpecMap (originalOldZeroPolynomialScalar K) := by
  have q : exactSpecMap (originalWireZeroCartanQuotient K) ≫ originalWireSurfaceToPolynomial K =
      exactSpecMap (originalOldZeroPolynomialScalar K) := by
    simp only [originalWireSurfaceToPolynomial, originalOldZeroPolynomialScalar, exactSpecMap,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  calc
    _ = independentOldZeroCartanToOld K ≫ (independentOldRawInAmbient K ≫
        originalRawAmbientToPolynomial K) := by
      simp only [Category.assoc, rawAmbientToLine_over_polynomial]
    _ = (independentOldZeroCartanToOld K ≫ independentOldRawWireProjection K) ≫
        originalWireSurfaceToPolynomial K := by
      rw [← independentOldRawWireProjection_over_polynomial K, Category.assoc]
    _ = (independentOldZeroCartanToBase K ≫ exactSpecMap (originalWireZeroCartanQuotient K)) ≫
        originalWireSurfaceToPolynomial K := by
      rw [(independentOldZeroCartan_isPullback K).w]
    _ = _ := by rw [Category.assoc, q]

def originalOldZeroRelativeFactor (j : Option (Fin 4)) :
    independentOldZeroCartanScheme K ⟶ markedP1 (OriginalWireZeroCartanRing K) :=
  (lineStandardBaseChange_isPullback (originalOldZeroPolynomialScalar K)).lift
    (independentOldZeroCartanToOld K ≫ independentOldRawInAmbient K ≫ rawAmbientToLine K j)
    (independentOldZeroCartanToBase K) (originalOldZeroRawFactor_over_polynomial K j)

theorem originalOldZeroRelativeFactor_reads_raw (j : Option (Fin 4)) :
    originalOldZeroRelativeFactor K j ≫ lineStandardBaseChangeMap (originalOldZeroPolynomialScalar K) =
      independentOldZeroCartanToOld K ≫ independentOldRawInAmbient K ≫ rawAmbientToLine K j :=
  (lineStandardBaseChange_isPullback (originalOldZeroPolynomialScalar K)).lift_fst _ _ _

theorem originalOldZeroRelativeFactor_reads_base (j : Option (Fin 4)) :
    originalOldZeroRelativeFactor K j ≫ lineToBase (OriginalWireZeroCartanRing K) =
      independentOldZeroCartanToBase K :=
  (lineStandardBaseChange_isPullback (originalOldZeroPolynomialScalar K)).lift_snd _ _ _

#print axioms originalOldZeroRawFactor_over_polynomial
#print axioms originalOldZeroRelativeFactor_reads_raw
#print axioms originalOldZeroRelativeFactor_reads_base
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
