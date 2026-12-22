import D5ActualOriginalOldSameUEndDegreeTwoTopColumnTyping
import D5ActualOriginalOldSameUEndDegreeTwoForwardRepresentationOn

/-! Pin the two original row predicates before specializing to the
same chosen old T₀. A literal top cycle then has the witness from the
variable-open interface. No positive cohomology quotient is chosen. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
universe u
variable (K : Type u) [Field K] [CharZero K]

private abbrev degreeTwoTopRowExact (M : (literalSixChartScheme K).Modules) (n : ℕ) : Prop :=
  Function.Exact
    (nativeD5OriginalCechSectionDifferential K M (nativeD5OriginalOldSameUEndDegreeTwoTopOpen K) n)
    (nativeD5OriginalCechSectionDifferential K M (nativeD5OriginalOldSameUEndDegreeTwoTopOpen K) (n + 1))

section TypedTop
variable (T : (literalSixChartScheme K).Modules)
variable (P : NativeD5OriginalEndCechTopColumnTwo K T)

abbrev NativeD5OriginalEndCechTopFirstRowExactTwo (n : ℕ) : Prop :=
  degreeTwoTopRowExact K P.1.J n

abbrev NativeD5OriginalEndCechTopSecondRowExactTwo (n : ℕ) : Prop :=
  degreeTwoTopRowExact K P.2.1.J n
end TypedTop

variable (U : (independentOldRawScheme K).Modules)

abbrev NativeD5OriginalOldSameUEndTopFirstRowExactTwo :=
  NativeD5OriginalEndCechTopFirstRowExactTwo K (nativeD5OriginalOldSameUEndTopBundleTwo K U)

abbrev NativeD5OriginalOldSameUEndTopSecondRowExactTwo :=
  NativeD5OriginalEndCechTopSecondRowExactTwo K (nativeD5OriginalOldSameUEndTopBundleTwo K U)

variable (P : NativeD5OriginalOldSameUEndTopColumnTwo K U)
local notation "T₀" => nativeD5OriginalOldSameUEndTopBundleTwo K U
local notation "V₀" => nativeD5OriginalOldSameUEndDegreeTwoTopOpen K

theorem nativeD5OriginalOldSameUEnd_degreeTwoTopForwardRepresentation
    (x : NativeD5OriginalOldSameUEndTopCycleTwo K U)
    (row₂ : NativeD5OriginalOldSameUEndTopFirstRowExactTwo K U P 1)
    (row₁ : NativeD5OriginalOldSameUEndTopSecondRowExactTwo K U P 0) :
    ∃ z : NativeD5OriginalOldSameUEndTopSectionTwo K U P,
      nativeD5OriginalOldSameUEndDegreeTwoRepresents K U P z x := by
  have hclosed : nativeD5OriginalEndSheafTopDifferential K T₀ 2 x.val = 0 := x.property
  exact nativeD5OriginalOldSameUEnd_degreeTwoForwardRepresentationOn K U P V₀ x.val
    hclosed row₂ row₁

#print axioms nativeD5OriginalOldSameUEnd_degreeTwoTopForwardRepresentation
end HigherReconstruction.D5ActualAffine
end
