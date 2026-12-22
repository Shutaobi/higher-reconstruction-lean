import D5ActualKMSpinPlusWallNativeHalvesToOriginal32
import D5ActualKMSpinPlusWallMixedSchemeAgreement

/-! The two true halves meet compatibly in the same independent
32-chart closure, by the checked original reciprocal overlap. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMPrincipalRingScheme HROriginalKMIndependentOldRawAtlas
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem actualKMSpinPlusWallNativeHalvesToOriginal32_agree :
    exactSpecMap (actualKMSpinPlusWallUOpenToMixed K) ≫ actualKMSpinPlusWallUHalfToOriginal32 K =
      exactSpecMap (actualKMSpinPlusWallVLineToMixed K) ≫ actualKMSpinPlusWallVHalfToOriginal32 K := by
  simpa only [actualKMSpinPlusWallUHalfToOriginal32,actualKMSpinPlusWallVHalfToOriginal32,
    exactSpecMap,Category.assoc] using
    congrArg (fun f => f ≫ (nativeToIndependentOldRawIso K).hom) (actualKMSpinPlusWallOriginalMixedLegs_agree K)

#print axioms actualKMSpinPlusWallNativeHalvesToOriginal32_agree
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
