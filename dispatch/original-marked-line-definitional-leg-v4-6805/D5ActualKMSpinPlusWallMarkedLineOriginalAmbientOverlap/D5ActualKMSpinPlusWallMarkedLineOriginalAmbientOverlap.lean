import D5ActualKMSpinPlusWallMarkedLineToIndependentOldRaw
import D5ActualKMSpinPlusWallStandardToOriginal
import D5ActualKMSpinPlusWallOpenGluingSameMap
import D5ActualKMSpinPlusWallOriginal32FirstRatioCommon

/-! Preserve the original raw ambient and the actual original mixed
overlap, not just the two endpoint labels, in the marked transport. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMPrincipalRingScheme HROriginalKMIndependentOldRawAtlas
open HROriginalKMOriginalRawGraphIntoAmbient
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
variable (K : Type u) [Field K] [CharZero K]
local notation "Wb" => ActualKMSpinPlusWallBase K
local notation "E" => nativeOrdinaryMarkedProjectiveIso Wb
local notation "M" => actualKMSpinPlusWallMarkedLineToIndependentOldRaw K
local notation "l" => (exactPrincipalSpec (actualKMSpinPlusWallUSixthDenom K) ≫ nativeOrdinaryMarkedLeft Wb)
local notation "r" => nativeOrdinaryMarkedRight Wb
local notation "jU" => exactSpecMap (actualKMSpinPlusWallUOpenToMixed K)
local notation "jV" => exactSpecMap (actualKMSpinPlusWallVLineToMixed K)

theorem actualKMSpinPlusWallMarkedLineToIndependentOldRaw_via_native :
    M = ((E).inv ≫ actualKMSpinPlusWallStandardToOriginal K) ≫ (nativeToIndependentOldRawIso K).hom := by
  simp only [actualKMSpinPlusWallMarkedLineToIndependentOldRaw,
    actualKMSpinPlusWallStandardToIndependentOldRaw, actualKMSpinPlusWallStandardToOriginal,
    actualKMSpinPlusWallOpenGluingToIndependentOldRaw_via_native, Category.assoc]

theorem actualKMSpinPlusWallMarkedLineToIndependentOldRaw_ambient :
    M ≫ independentOldRawInAmbient K =
      ((E).inv ≫ actualKMSpinPlusWallStandardToOriginal K) ≫ originalRawGraphToGluedAmbient K := by
  rw [actualKMSpinPlusWallMarkedLineToIndependentOldRaw_via_native]
  simp only [Category.assoc, nativeToIndependentOldRawIso_ambient]

theorem actualKMSpinPlusWallMarkedLineToIndependentOldRaw_overlap_legs :
    jU ≫ (l ≫ M) = jU ≫ actualKMSpinPlusWallUHalfToOriginal32 K ∧
      jV ≫ (r ≫ M) = jV ≫ actualKMSpinPlusWallVHalfToOriginal32 K :=
  ⟨congrArg (fun f => jU ≫ f) (actualKMSpinPlusWallMarkedLineToIndependentOldRaw_left K),
    congrArg (fun f => jV ≫ f) (actualKMSpinPlusWallMarkedLineToIndependentOldRaw_right K)⟩

theorem actualKMSpinPlusWallMarkedLineToIndependentOldRaw_overlap :
    jU ≫ (l ≫ M) = jV ≫ (r ≫ M) := by
  obtain ⟨hU, hV⟩ := actualKMSpinPlusWallMarkedLineToIndependentOldRaw_overlap_legs K
  exact hU.trans ((actualKMSpinPlusWallNativeHalvesToOriginal32_agree K).trans hV.symm)

theorem actualKMSpinPlusWallMarkedLineToIndependentOldRaw_overlap_firstRatio :
    jU ≫ (l ≫ (M ≫ actualKMSpinPlusOriginal32FirstRatio K)) =
      jV ≫ (r ≫ (M ≫ actualKMSpinPlusOriginal32FirstRatio K)) := by
  simpa only [Category.assoc] using
    congrArg (fun f => f ≫ actualKMSpinPlusOriginal32FirstRatio K)
      (actualKMSpinPlusWallMarkedLineToIndependentOldRaw_overlap K)

#print axioms actualKMSpinPlusWallMarkedLineToIndependentOldRaw_via_native
#print axioms actualKMSpinPlusWallMarkedLineToIndependentOldRaw_ambient
#print axioms actualKMSpinPlusWallMarkedLineToIndependentOldRaw_overlap_legs
#print axioms actualKMSpinPlusWallMarkedLineToIndependentOldRaw_overlap
#print axioms actualKMSpinPlusWallMarkedLineToIndependentOldRaw_overlap_firstRatio
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
