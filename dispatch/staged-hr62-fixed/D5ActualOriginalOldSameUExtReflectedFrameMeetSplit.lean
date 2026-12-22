import D5ActualOriginalOldSameUExtReflectedAnchoredQuotient
import D5ActualChartLocalFiniteLiftMeet

/-! The actual reflected old cocycle extension splits after
restriction to the one specified old frame open. Express the
splitting as a map on the ordinary same-open meet coefficients;
there is no assertion of a section of the original global q. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
universe u v

variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)
local notation "T₀" =>
  NativeD5NamedOldGraphInput.nativeChosenBundle (nativeD5IndependentOldActualGraphInput K) U
variable (c : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T₀) ⊤ 1)
variable (closed : nativeD5OriginalEndSheafTopDifferential K T₀ 1 c = 0)

theorem nativeD5OriginalOldSameUExtReflected_finiteFrameMeetSplit
    {I : Type v} [Fintype I] [DecidableEq I]
    (V : (literalSixChartScheme K).Opens)
    (a : Fin 6) (ha : V ≤ nativeD5OriginalSixOrderedAtlas K a)
    (P : NativeActualChartFreeRetract U (nativeD5OriginalOldOpenOfNative K V) I) :
    let S := nativeD5OriginalOldSameUExtOrdinaryReflected K U c closed
    let W := nativeD5OriginalOldOpenOfNative K V
    ∃ j : nativeActualMeetCoefficientSheaf W U ⟶ nativeActualMeetCoefficientSheaf W S.middle,
      j ≫ nativeActualMeetCoefficientModuleMap W S.quotient =
        𝟙 (nativeActualMeetCoefficientSheaf W U) := by
  let S := nativeD5OriginalOldSameUExtOrdinaryReflected K U c closed
  obtain ⟨w, hw⟩ := nativeActualChartProjectedFrameVector_lifts P S.quotient
    (nativeD5OriginalOldSameUExtReflected_anchoredQuotientSurjective K U c closed V a ha)
  exact ⟨nativeActualChartLocalFiniteLiftMeet P w,
    nativeActualChartLocalFiniteLiftMeet_isSection P S.quotient w hw⟩

#print axioms nativeD5OriginalOldSameUExtReflected_finiteFrameMeetSplit
end HigherReconstruction.D5ActualAffine
end
