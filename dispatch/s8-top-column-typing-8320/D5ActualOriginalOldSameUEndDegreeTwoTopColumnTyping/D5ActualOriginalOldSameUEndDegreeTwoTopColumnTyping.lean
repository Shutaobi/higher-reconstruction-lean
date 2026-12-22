import D5ActualOriginalOldSameUEndDegreeTwoTopCycle

/-! Pin the column and two local-section hypotheses over the actual
original top cover before specializing to the old chosen bundle.
The specializations are entire dependent functions, not new choices
of columns, quotient arrows, or affine lifts. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
universe u
variable (K : Type u) [Field K] [CharZero K]

section TypedColumn
variable (T : (literalSixChartScheme K).Modules)

abbrev NativeD5OriginalEndCechTopColumnTwo :=
  @NativeActualModuleInjectiveCokernelColumn (literalSixChartScheme K)
    (@nativeActualMeetEndModuleSheaf (literalSixChartScheme K) T)

variable (P : NativeD5OriginalEndCechTopColumnTwo K T)

abbrev NativeD5OriginalEndCechTopFirstLocalSurjectiveTwo (n : ℕ) : Prop :=
  NativeD5OriginalCechTopLocalSectionSurjective K
    (M := P.1.J) (N := cokernel P.1.f) (cokernel.π P.1.f) n

abbrev NativeD5OriginalEndCechTopSecondLocalSurjectiveTwo (n : ℕ) : Prop :=
  NativeD5OriginalCechTopLocalSectionSurjective K
    (M := P.2.1.J) (N := cokernel P.2.1.f) (cokernel.π P.2.1.f) n

end TypedColumn

variable (U : (independentOldRawScheme K).Modules)

abbrev NativeD5OriginalOldSameUEndTopColumnTwo :=
  NativeD5OriginalEndCechTopColumnTwo K (nativeD5OriginalOldSameUEndTopBundleTwo K U)

abbrev NativeD5OriginalOldSameUEndTopFirstLocalSurjectiveTwo :=
  NativeD5OriginalEndCechTopFirstLocalSurjectiveTwo K (nativeD5OriginalOldSameUEndTopBundleTwo K U)

abbrev NativeD5OriginalOldSameUEndTopSecondLocalSurjectiveTwo :=
  NativeD5OriginalEndCechTopSecondLocalSurjectiveTwo K (nativeD5OriginalOldSameUEndTopBundleTwo K U)

#print axioms NativeD5OriginalOldSameUEndTopColumnTwo
#print axioms NativeD5OriginalOldSameUEndTopFirstLocalSurjectiveTwo
#print axioms NativeD5OriginalOldSameUEndTopSecondLocalSurjectiveTwo
end HigherReconstruction.D5ActualAffine
end
