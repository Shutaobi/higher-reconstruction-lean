import D5ActualOriginalOldSameUEndDegreeTwoTopForwardRepresentation
import D5ActualOriginalEndCechTopCohTwoClassCoverage

/-! Read a class in the actual top H² quotient through a closed cochain
and the literal second-cokernel witness. Only the two original row
exactness hypotheses are required. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
universe u
variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)
variable (P : NativeD5OriginalOldSameUEndTopColumnTwo K U)
local notation "T₀" => nativeD5OriginalOldSameUEndTopBundleTwo K U

theorem nativeD5OriginalOldSameUEnd_degreeTwoCohClass_hasForwardRepresentative
    (h : nativeD5OriginalEndSheafTopPositiveCoh K T₀ 1)
    (row₂ : NativeD5OriginalOldSameUEndTopFirstRowExactTwo K U P 1)
    (row₁ : NativeD5OriginalOldSameUEndTopSecondRowExactTwo K U P 0) :
    ∃ (x : NativeD5OriginalOldSameUEndTopCycleTwo K U)
      (z : NativeD5OriginalOldSameUEndTopSectionTwo K U P),
      nativeD5OriginalEndCechTopCohTwoClass K T₀ x = h ∧
        nativeD5OriginalOldSameUEndDegreeTwoRepresents K U P z x := by
  obtain ⟨x, hx⟩ := nativeD5OriginalEndCechTopCohTwoClass_surjective K T₀ h
  obtain ⟨z, hz⟩ := nativeD5OriginalOldSameUEnd_degreeTwoTopForwardRepresentation K U P x row₂ row₁
  exact ⟨x, z, hx, hz⟩

#print axioms nativeD5OriginalOldSameUEnd_degreeTwoCohClass_hasForwardRepresentative
end HigherReconstruction.D5ActualAffine
end
