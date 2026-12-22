import D5ActualOriginalOldSameUExtReflectedArrows
import D5ActualOriginalOldTransportOpenInverse
import D5ActualOriginalOldTransportInclusionSections
import D5ActualOriginalSameUExtInclusionSectionInjective

/-! The inclusion of the actual reflected old extension is
injective on every old open. The literal 7433 first-coordinate
read survives the same two original inverse open maps. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
universe u

variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)
local notation "T₀" =>
  NativeD5NamedOldGraphInput.nativeChosenBundle (nativeD5IndependentOldActualGraphInput K) U
variable (c : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T₀) ⊤ 1)
variable (closed : nativeD5OriginalEndSheafTopDifferential K T₀ 1 c = 0)

theorem nativeD5OriginalOldSameUExtReflected_inclusion_sectionInjective
    (W : (independentOldRawScheme K).Opens) :
    Function.Injective (fun z : chartSections W U =>
      (nativeD5OriginalOldSameUExtOrdinaryReflected K U c closed).inclusion.val.app (op W) z) := by
  let V := nativeD5OriginalNativeOpenOfOld K W
  let R := nativeD5OriginalOldSameUExtOrdinaryReflected K U c closed
  let S := nativeD5OriginalSameUExtOrdinaryExactSequence K T₀ c closed
  let w := nativeD5OriginalOldSameUExtReflectedMiddleIso K U c closed
  let goal (L : (independentOldRawScheme K).Opens) :=
    Function.Injective (fun z : chartSections L U => R.inclusion.val.app (op L) z)
  have h : goal (nativeD5OriginalOldOpenOfNative K V) :=
    nativeD5OriginalOldTransport_inclusion_sectionInjective K R.inclusion w S.inclusion
      (nativeD5OriginalOldSameUExtReflected_inclusion_map K U c closed) V
      (nativeD5OriginalSameUExtInclusion_sectionInjective K T₀ c V)
  have same : nativeD5OriginalOldOpenOfNative K V = W :=
    nativeD5OriginalOldOpenOfNative_nativeOpenOfOld K W
  exact (show goal W from same ▸ h)

#print axioms nativeD5OriginalOldSameUExtReflected_inclusion_sectionInjective
end HigherReconstruction.D5ActualAffine
end
