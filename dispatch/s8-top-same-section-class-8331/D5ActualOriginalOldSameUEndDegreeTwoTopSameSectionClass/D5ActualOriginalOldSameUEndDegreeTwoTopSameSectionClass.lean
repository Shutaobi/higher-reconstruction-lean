import D5ActualOriginalOldSameUEndDegreeTwoTopColumnTyping
import D5ActualOriginalOldSameUEndDegreeTwoSameSectionChoices

/-! At the original top open the H² class of a representative is
determined by its actual Q₂ section. This is the same-section
comparison used when a signed representative has section -(-z).
No forward or reverse map on the quotients is taken as a premise. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
universe u
variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)
variable (P : NativeD5OriginalOldSameUEndTopColumnTwo K U)
local notation "T₀" => nativeD5OriginalOldSameUEndTopBundleTwo K U
local notation "V₀" => nativeD5OriginalOldSameUEndDegreeTwoTopOpen K

theorem nativeD5OriginalOldSameUEnd_degreeTwoTopSameSectionClass
    (z : NativeD5OriginalOldSameUEndTopSectionTwo K U P)
    (x y : NativeD5OriginalOldSameUEndTopCycleTwo K U)
    (first : NativeD5OriginalOldSameUEndTopFirstLocalSurjectiveTwo K U P 0)
    (hx : nativeD5OriginalOldSameUEndDegreeTwoRepresents K U P z x)
    (hy : nativeD5OriginalOldSameUEndDegreeTwoRepresents K U P z y) :
    nativeD5OriginalEndCechTopCohTwoClass K T₀ y =
      nativeD5OriginalEndCechTopCohTwoClass K T₀ x := by
  let E := @nativeActualMeetEndModuleSheaf (literalSixChartScheme K) T₀
  have hx' : nativeD5OriginalCechDegreeTwoRepresentsOn K (E := E) P V₀ z x.val := hx
  have hy' : nativeD5OriginalCechDegreeTwoRepresentsOn K (E := E) P V₀ z y.val := hy
  unfold nativeD5OriginalCechDegreeTwoRepresentsOn at hx' hy'
  obtain ⟨a, b, hq, hd, hj⟩ := hx'
  obtain ⟨a', b', hq', hd', hj'⟩ := hy'
  obtain ⟨e, he⟩ := nativeD5OriginalOldSameUEnd_degreeTwoSameSectionChoices K U P V₀
    z a a' b b' x.val y.val first hq hq' hd hd' hj hj'
  exact nativeD5OriginalEndCechTopCohTwoClass_eq_of_boundary K T₀ x y e he

#print axioms nativeD5OriginalOldSameUEnd_degreeTwoTopSameSectionClass
end HigherReconstruction.D5ActualAffine
end
