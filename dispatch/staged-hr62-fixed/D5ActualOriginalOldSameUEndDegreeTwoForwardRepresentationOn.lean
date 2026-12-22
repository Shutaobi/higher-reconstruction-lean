import D5ActualOriginalOldSameUEndDegreeTwoRepresentation
import D5ActualOriginalOldSameUEndDegreeTwoForwardPrimitives
import D5ActualOriginalOldSameUEndDegreeTwoSecondCokernel

/-! On a variable actual open, the first two horizontal primitives
yield the literal second-cokernel witness for the same End cochain.
There is no top quotient or choice here. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
universe u
variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)
variable (P : NativeActualModuleInjectiveCokernelColumn
  (nativeActualMeetEndModuleSheaf
    ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U)))
variable (V : (literalSixChartScheme K).Opens)

theorem nativeD5OriginalOldSameUEnd_degreeTwoForwardRepresentationOn
    (c : NativeD5OriginalCechSectionSlots K
      (nativeActualMeetEndModuleSheaf
        ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U)) V 2)
    (hc : nativeD5OriginalCechSectionDifferential K
      (nativeActualMeetEndModuleSheaf
        ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U)) V 2 c = 0)
    (row₂ : Function.Exact (nativeD5OriginalCechSectionDifferential K P.1.J V 1)
      (nativeD5OriginalCechSectionDifferential K P.1.J V 2))
    (row₁ : Function.Exact (nativeD5OriginalCechSectionDifferential K P.2.1.J V 0)
      (nativeD5OriginalCechSectionDifferential K P.2.1.J V 1)) :
    ∃ z : chartSections V (cokernel P.2.1.f),
      nativeD5OriginalCechDegreeTwoRepresentsOn K P V z c := by
  obtain ⟨b, a, hb, ha⟩ :=
    nativeD5OriginalOldSameUEnd_degreeTwoForwardPrimitives K U P V c hc row₂ row₁
  obtain ⟨z, hz, _⟩ :=
    nativeD5OriginalOldSameUEnd_degreeTwoSecondCokernel_glue K U P V b a ha
  refine ⟨z, ?_⟩
  unfold nativeD5OriginalCechDegreeTwoRepresentsOn
  exact ⟨a, b, hz.symm, ha, hb⟩

#print axioms nativeD5OriginalOldSameUEnd_degreeTwoForwardRepresentationOn
end HigherReconstruction.D5ActualAffine
end
