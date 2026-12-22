import D5ActualOriginalOldSameUEndDegreeTwoSectionProjection

/-! Addition on the actual right section quotient, and the sum read
for its negative representatives. This is the quotient's own addition,
specialized at the original top opening and the same chosen End column. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
universe u

private theorem degreeTwo_section_neg_add {A : Type u} [AddCommGroup A] (x y : A) :
    -(x + y) = -x + -y := by
  rw [neg_add_rev, add_comm (-y) (-x)]

section SchemeColumn
variable {X : Scheme.{u}} {E : X.Modules}
variable (P : @NativeActualModuleInjectiveCokernelColumn X E) (V : X.Opens)
local notation "Q₂" => NativeActualModuleCokernelColumnTwoSections P V

def nativeActualSecondCokernelSectionQuotientAdd :
    Add (NativeActualSecondCokernelSectionQuotient P V) :=
  (inferInstance : Add (Q₂ ⧸ nativeActualSecondCokernelSectionBoundary P V))

theorem nativeActualSecondCokernelSectionClass_add (z z' : Q₂) :
    nativeActualSecondCokernelSectionClass P V (z + z') =
      @Add.add _ (nativeActualSecondCokernelSectionQuotientAdd P V)
        (nativeActualSecondCokernelSectionClass P V z)
        (nativeActualSecondCokernelSectionClass P V z') := rfl

theorem nativeActualSecondCokernelSectionClass_neg_add (z z' : Q₂) :
    nativeActualSecondCokernelSectionClass P V (-(z + z')) =
      @Add.add _ (nativeActualSecondCokernelSectionQuotientAdd P V)
        (nativeActualSecondCokernelSectionClass P V (-z))
        (nativeActualSecondCokernelSectionClass P V (-z')) :=
  (congrArg (fun w : Q₂ => nativeActualSecondCokernelSectionClass P V w)
    (degreeTwo_section_neg_add z z')).trans
    (nativeActualSecondCokernelSectionClass_add P V (-z) (-z'))

end SchemeColumn

variable (K : Type u) [Field K] [CharZero K]

section TypedTop
variable (T : (literalSixChartScheme K).Modules)
variable (P : @NativeActualModuleInjectiveCokernelColumn (literalSixChartScheme K)
  (@nativeActualMeetEndModuleSheaf (literalSixChartScheme K) T))

abbrev nativeD5OriginalEndCechTopActualSectionQuotientAddTwo :=
  @nativeActualSecondCokernelSectionQuotientAdd (literalSixChartScheme K)
    (@nativeActualMeetEndModuleSheaf (literalSixChartScheme K) T)
    P (nativeD5OriginalOldSameUEndDegreeTwoTopOpen K)

end TypedTop

variable (U : (independentOldRawScheme K).Modules)

abbrev nativeD5OriginalOldSameUEndTopActualSectionQuotientAddTwo :=
  nativeD5OriginalEndCechTopActualSectionQuotientAddTwo K (nativeD5OriginalOldSameUEndTopBundleTwo K U)

#print axioms nativeActualSecondCokernelSectionClass_add
#print axioms nativeActualSecondCokernelSectionClass_neg_add
#print axioms nativeD5OriginalOldSameUEndTopActualSectionQuotientAddTwo
end HigherReconstruction.D5ActualAffine
end
