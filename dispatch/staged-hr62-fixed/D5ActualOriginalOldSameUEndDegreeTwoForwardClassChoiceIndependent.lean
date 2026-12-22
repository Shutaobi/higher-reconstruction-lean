import D5ActualOriginalOldSameUEndDegreeTwoRepresentativeBoundaryTransport
import D5ActualOriginalOldSameUEndDegreeTwoSectionProjection
import D5ActualOriginalEndCechTopCohTwoClassExactRelation

/-! The negative Q₂ section class is independent of both levels of
ordinary representatives of an actual top H² class: of the End
closed cochain, and of the two original horizontal primitives.
Only horizontal exactness in degree one for I₀ is used here. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
universe u
variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)
local notation "T₀" => nativeD5OriginalOldSameUEndTopBundleTwo K U
local notation "V₀" => nativeD5OriginalOldSameUEndDegreeTwoTopOpen K
variable (P : @NativeActualModuleInjectiveCokernelColumn (literalSixChartScheme K)
  (@nativeActualMeetEndModuleSheaf (literalSixChartScheme K) T₀))

theorem nativeD5OriginalOldSameUEnd_degreeTwoForwardClass_choiceIndependent
    (x y : NativeD5OriginalOldSameUEndTopCycleTwo K U)
    (z z' : NativeD5OriginalOldSameUEndTopSectionTwo K U P)
    (rowExact : Function.Exact (nativeD5OriginalCechSectionDifferential K P.1.J V₀ 0)
      (nativeD5OriginalCechSectionDifferential K P.1.J V₀ 1))
    (hx : nativeD5OriginalOldSameUEndDegreeTwoRepresents K U P z x)
    (hy : nativeD5OriginalOldSameUEndDegreeTwoRepresents K U P z' y)
    (h : nativeD5OriginalEndCechTopCohTwoClass K T₀ y =
      nativeD5OriginalEndCechTopCohTwoClass K T₀ x) :
    nativeD5OriginalOldSameUEndTopActualSectionClassTwo K U P (-z) =
      nativeD5OriginalOldSameUEndTopActualSectionClassTwo K U P (-z') := by
  obtain ⟨e, he⟩ := (nativeD5OriginalEndCechTopCohTwoClass_eq_iff_boundary K T₀ x y).mp h
  have v := nativeD5OriginalOldSameUEnd_degreeTwoSectionBoundary_of_cocycleBoundary
    K U P V₀ x.val y.val e z z' rowExact he hx hy
  exact (@nativeActualSecondCokernelSectionClass_neg_eq_iff (literalSixChartScheme K)
    (@nativeActualMeetEndModuleSheaf (literalSixChartScheme K) T₀) P V₀ z z').mpr v

#print axioms nativeD5OriginalOldSameUEnd_degreeTwoForwardClass_choiceIndependent
end HigherReconstruction.D5ActualAffine
end
