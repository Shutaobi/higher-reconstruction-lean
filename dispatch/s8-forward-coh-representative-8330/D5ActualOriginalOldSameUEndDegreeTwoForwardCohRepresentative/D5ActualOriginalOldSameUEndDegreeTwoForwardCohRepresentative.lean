import D5ActualOriginalOldSameUEndDegreeTwoTopColumnTyping
import D5ActualOriginalEndCechTopCohTwoClassCoverage
import D5ActualOriginalOldSameUEndDegreeTwoForwardPrimitives
import D5ActualOriginalOldSameUEndDegreeTwoSecondCokernel

/-! Every class in the original H² Čech quotient has an original
closed cochain and a second-cokernel section realizing the two
horizontal primitives, once their two actual row exactness statements
are supplied. No choice or well-definedness assertion is used here. -/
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

theorem nativeD5OriginalOldSameUEnd_degreeTwoCohClass_hasForwardRepresentative
    (h : nativeD5OriginalEndSheafTopPositiveCoh K T₀ 1)
    (row₂ : Function.Exact (nativeD5OriginalCechSectionDifferential K P.1.J V₀ 1)
      (nativeD5OriginalCechSectionDifferential K P.1.J V₀ 2))
    (row₁ : Function.Exact (nativeD5OriginalCechSectionDifferential K P.2.1.J V₀ 0)
      (nativeD5OriginalCechSectionDifferential K P.2.1.J V₀ 1)) :
    ∃ (x : NativeD5OriginalOldSameUEndTopCycleTwo K U)
      (z : NativeD5OriginalOldSameUEndTopSectionTwo K U P),
      nativeD5OriginalEndCechTopCohTwoClass K T₀ x = h ∧
        nativeD5OriginalOldSameUEndDegreeTwoRepresents K U P z x := by
  obtain ⟨x, hx⟩ := nativeD5OriginalEndCechTopCohTwoClass_surjective K T₀ h
  have hclosed : nativeD5OriginalEndSheafTopDifferential K T₀ 2 x.val = 0 := x.property
  obtain ⟨b, a, hb, ha⟩ := nativeD5OriginalOldSameUEnd_degreeTwoForwardPrimitives
    K U P V₀ x.val hclosed row₂ row₁
  obtain ⟨z, hz, _⟩ := nativeD5OriginalOldSameUEnd_degreeTwoSecondCokernel_glue K U P V₀ b a ha
  refine ⟨x, z, hx, ?_⟩
  change nativeD5OriginalCechDegreeTwoRepresentsOn K P V₀ z x.val
  exact ⟨a, b, hz.symm, ha, hb⟩

#print axioms nativeD5OriginalOldSameUEnd_degreeTwoCohClass_hasForwardRepresentative
end HigherReconstruction.D5ActualAffine
end
