import D5ActualOriginalOldSameUEndDegreeTwoTopCycle

/-! The ordinary projection of the actual Q₂ sections by the literal
image of Γ(q₁), and its unsigned and negative representative reads.
At the original top open this is the right carrier of the comparison;
it is not assigned any derived-global-section interpretation here. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
universe u

private theorem actualSecondCokernel_neg_sub_neg {A : Type u} [AddCommGroup A] (x y : A) :
    -x - (-y) = y - x := by
  rw [sub_eq_add_neg, neg_neg, add_comm (-x) y, ← sub_eq_add_neg]

section SchemeColumn
variable {X : Scheme.{u}} {E : X.Modules}
variable (P : @NativeActualModuleInjectiveCokernelColumn X E) (V : X.Opens)
local notation "Q₂" => NativeActualModuleCokernelColumnTwoSections P V

abbrev nativeActualSecondCokernelSectionBoundary :=
  LinearMap.range ((cokernel.π P.2.1.f).val.app (op V)).hom

abbrev NativeActualSecondCokernelSectionQuotient : Type u :=
  Quotient (Submodule.quotientRel (nativeActualSecondCokernelSectionBoundary P V))

def nativeActualSecondCokernelSectionClass (z : Q₂) :
    NativeActualSecondCokernelSectionQuotient P V :=
  Submodule.Quotient.mk (p := nativeActualSecondCokernelSectionBoundary P V) z

theorem nativeActualSecondCokernelSectionClass_eq_iff (z z' : Q₂) :
    nativeActualSecondCokernelSectionClass P V z =
      nativeActualSecondCokernelSectionClass P V z' ↔
    ∃ s : chartSections V P.2.1.J,
      ((cokernel.π P.2.1.f).val.app (op V) s : Q₂) = z - z' := by
  let B := nativeActualSecondCokernelSectionBoundary P V
  change Submodule.Quotient.mk (p := B) z = Submodule.Quotient.mk (p := B) z' ↔ z - z' ∈ B
  exact Submodule.Quotient.eq B

theorem nativeActualSecondCokernelSectionClass_neg_eq_iff (z z' : Q₂) :
    nativeActualSecondCokernelSectionClass P V (-z) =
      nativeActualSecondCokernelSectionClass P V (-z') ↔
    ∃ s : chartSections V P.2.1.J,
      ((cokernel.π P.2.1.f).val.app (op V) s : Q₂) = z' - z := by
  simpa only [actualSecondCokernel_neg_sub_neg] using
    nativeActualSecondCokernelSectionClass_eq_iff P V (-z) (-z')

end SchemeColumn

variable (K : Type u) [Field K] [CharZero K]

section TypedTop
variable (T : (literalSixChartScheme K).Modules)
variable (P : @NativeActualModuleInjectiveCokernelColumn (literalSixChartScheme K)
  (@nativeActualMeetEndModuleSheaf (literalSixChartScheme K) T))

abbrev NativeD5OriginalEndCechTopActualSectionQuotientTwo :=
  @NativeActualSecondCokernelSectionQuotient (literalSixChartScheme K)
    (@nativeActualMeetEndModuleSheaf (literalSixChartScheme K) T)
    P (nativeD5OriginalOldSameUEndDegreeTwoTopOpen K)

abbrev nativeD5OriginalEndCechTopActualSectionClassTwo :=
  @nativeActualSecondCokernelSectionClass (literalSixChartScheme K)
    (@nativeActualMeetEndModuleSheaf (literalSixChartScheme K) T)
    P (nativeD5OriginalOldSameUEndDegreeTwoTopOpen K)

end TypedTop

variable (U : (independentOldRawScheme K).Modules)

abbrev NativeD5OriginalOldSameUEndTopActualSectionQuotientTwo :=
  NativeD5OriginalEndCechTopActualSectionQuotientTwo K (nativeD5OriginalOldSameUEndTopBundleTwo K U)

abbrev nativeD5OriginalOldSameUEndTopActualSectionClassTwo :=
  nativeD5OriginalEndCechTopActualSectionClassTwo K (nativeD5OriginalOldSameUEndTopBundleTwo K U)

#print axioms nativeActualSecondCokernelSectionClass_eq_iff
#print axioms nativeActualSecondCokernelSectionClass_neg_eq_iff
#print axioms nativeD5OriginalOldSameUEndTopActualSectionClassTwo
end HigherReconstruction.D5ActualAffine
end
