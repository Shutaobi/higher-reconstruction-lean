import D5ActualKMSpinPlusWallOriginalUSixthOpen
import D5ActualKMSpinPlusWallV2Affine
import HROriginalKMIndependentOldRawIsoOverWire

/-! The two original spin-plus affine halves land in the same
independently glued 32-frame raw graph closure. The independent raw
ambient arrow and the exact Wire projection both read back literally. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMPrincipalRingScheme HROriginalKMIndependentOldRawAtlas HROriginalSecondSixthGlue
open HROriginalKMOriginalRawGraphIntoAmbient HROriginalKMNamedSixFaithfulTarget
universe u
variable (K : Type u) [Field K] [CharZero K]

def actualKMSpinPlusWallUHalfToOriginal32 :
    Spec (CommRingCat.of (ActualKMSpinPlusWallUSixthOpen K)) ⟶ independentOldRawScheme K :=
  exactSpecMap (actualKMSpinPlusWallOriginalUSixthRead K) ≫
    (literalSixChartIncl K none ≫ (nativeToIndependentOldRawIso K).hom)

def actualKMSpinPlusWallVHalfToOriginal32 :
    Spec (CommRingCat.of (Polynomial (ActualKMSpinPlusWallBase K))) ⟶ independentOldRawScheme K :=
  exactSpecMap (actualKMSpinPlusWallPivotRead K) ≫
    (literalSixChartIncl K (some (2 : Fin 5)) ≫ (nativeToIndependentOldRawIso K).hom)

theorem actualKMSpinPlusWallUHalfToOriginal32_ambient :
    actualKMSpinPlusWallUHalfToOriginal32 K ≫ independentOldRawInAmbient K =
      exactSpecMap (actualKMSpinPlusWallOriginalUSixthRead K) ≫
        (literalSixChartIncl K none ≫ originalRawGraphToGluedAmbient K) := by
  simp only [actualKMSpinPlusWallUHalfToOriginal32,Category.assoc,nativeToIndependentOldRawIso_ambient]

theorem actualKMSpinPlusWallVHalfToOriginal32_ambient :
    actualKMSpinPlusWallVHalfToOriginal32 K ≫ independentOldRawInAmbient K =
      exactSpecMap (actualKMSpinPlusWallPivotRead K) ≫
        (literalSixChartIncl K (some (2 : Fin 5)) ≫ originalRawGraphToGluedAmbient K) := by
  simp only [actualKMSpinPlusWallVHalfToOriginal32,Category.assoc,nativeToIndependentOldRawIso_ambient]

theorem actualKMSpinPlusWallUHalfToOriginal32_wire :
    actualKMSpinPlusWallUHalfToOriginal32 K ≫ independentOldRawWireProjection K =
      exactSpecMap (actualKMSpinPlusWallOriginalUSixthRead K) ≫
        (literalSixChartIncl K none ≫ originalSixWireProjection K) := by
  simp only [actualKMSpinPlusWallUHalfToOriginal32,Category.assoc,nativeToIndependentOldRawIso_over_wire]

theorem actualKMSpinPlusWallVHalfToOriginal32_wire :
    actualKMSpinPlusWallVHalfToOriginal32 K ≫ independentOldRawWireProjection K =
      exactSpecMap (actualKMSpinPlusWallPivotRead K) ≫
        (literalSixChartIncl K (some (2 : Fin 5)) ≫ originalSixWireProjection K) := by
  simp only [actualKMSpinPlusWallVHalfToOriginal32,Category.assoc,nativeToIndependentOldRawIso_over_wire]

#print axioms actualKMSpinPlusWallUHalfToOriginal32_ambient
#print axioms actualKMSpinPlusWallVHalfToOriginal32_ambient
#print axioms actualKMSpinPlusWallUHalfToOriginal32_wire
#print axioms actualKMSpinPlusWallVHalfToOriginal32_wire
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
