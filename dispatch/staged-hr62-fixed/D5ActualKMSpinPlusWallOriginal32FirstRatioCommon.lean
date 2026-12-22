import D5ActualKMSpinPlusWallNativeHalvesAgreeOriginal32
import HROriginalKMRawAmbientFiveFactorGlobal

/-! The same original first ratio, slot none of the checked five P¹
factors, is read on both affine halves in the independent 32 closure. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMPrincipalRingScheme HROriginalKMIndependentOldRawAtlas
open HROriginalKMMarkedP1 HROriginalRawAmbientFiveFactor HROriginalKMOriginalRawAmbientOverPolynomial
universe u
variable (K : Type u) [Field K] [CharZero K]

def actualKMSpinPlusOriginal32FirstRatio :
    independentOldRawScheme K ⟶ markedP1 (HROriginalWireBase.Raw K) :=
  independentOldRawInAmbient K ≫ rawAmbientToLine K (none : Option (Fin 4))

theorem actualKMSpinPlusOriginal32FirstRatio_over_polynomial :
    actualKMSpinPlusOriginal32FirstRatio K ≫ lineToBase (HROriginalWireBase.Raw K) =
      independentOldRawInAmbient K ≫ originalRawAmbientToPolynomial K := by
  simp only [actualKMSpinPlusOriginal32FirstRatio,Category.assoc,rawAmbientToLine_over_polynomial]

theorem actualKMSpinPlusWallOriginal32FirstRatio_common :
    exactSpecMap (actualKMSpinPlusWallUOpenToMixed K) ≫
      (actualKMSpinPlusWallUHalfToOriginal32 K ≫ actualKMSpinPlusOriginal32FirstRatio K) =
        exactSpecMap (actualKMSpinPlusWallVLineToMixed K) ≫
          (actualKMSpinPlusWallVHalfToOriginal32 K ≫ actualKMSpinPlusOriginal32FirstRatio K) := by
  simpa only [Category.assoc] using
    congrArg (fun f => f ≫ actualKMSpinPlusOriginal32FirstRatio K)
      (actualKMSpinPlusWallNativeHalvesToOriginal32_agree K)

#print axioms actualKMSpinPlusOriginal32FirstRatio_over_polynomial
#print axioms actualKMSpinPlusWallOriginal32FirstRatio_common
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
