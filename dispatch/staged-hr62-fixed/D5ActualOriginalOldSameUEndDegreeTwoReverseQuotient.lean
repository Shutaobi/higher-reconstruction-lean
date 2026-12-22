import D5ActualOriginalOldSameUEndDegreeTwoSignedClassRelation

/-! The ordinary reverse function on the actual section quotient of
Q₂ by the image of q₁. The target is the existing original top Coh at
index one. This construction supplies neither a derived comparison
nor an inverse to it. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
universe u
variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)
local notation "T₀" => nativeD5OriginalOldSameUEndTopBundleTwo K U

variable (P : NativeActualModuleInjectiveCokernelColumn (nativeActualMeetEndModuleSheaf T₀))

abbrev nativeD5OriginalOldSameUEndDegreeTwoTopSectionBoundary :=
  LinearMap.range ((cokernel.π P.2.1.f).val.app (op (⊤ : (literalSixChartScheme K).Opens))).hom

abbrev NativeD5OriginalOldSameUEndDegreeTwoTopSectionQuotient :=
  Quotient (Submodule.quotientRel (nativeD5OriginalOldSameUEndDegreeTwoTopSectionBoundary K U P))

variable (singletons : NativeD5OriginalCechTopLocalSectionSurjective K (cokernel.π P.2.1.f) 0)
variable (pairs : NativeD5OriginalCechTopLocalSectionSurjective K (cokernel.π P.1.f) 1)
variable (first : NativeD5OriginalCechTopLocalSectionSurjective K (cokernel.π P.1.f) 0)

def nativeD5OriginalOldSameUEndDegreeTwoReverseQuotient :
    NativeD5OriginalOldSameUEndDegreeTwoTopSectionQuotient K U P →
      nativeD5OriginalEndSheafTopPositiveCoh K T₀ 1 := by
  refine Quotient.lift (nativeD5OriginalOldSameUEndDegreeTwoSignedClassOfSection
    K U P singletons pairs) ?_
  intro z z' h
  have hz : z - z' ∈ nativeD5OriginalOldSameUEndDegreeTwoTopSectionBoundary K U P :=
    (Submodule.quotientRel_def (nativeD5OriginalOldSameUEndDegreeTwoTopSectionBoundary K U P)).mp h
  obtain ⟨s, hs⟩ := hz
  exact nativeD5OriginalOldSameUEnd_degreeTwoSignedClass_eq_of_sectionBoundary
    K U P singletons pairs first z z' s hs

theorem nativeD5OriginalOldSameUEnd_degreeTwoReverseQuotient_mk
    (z : chartSections ⊤ (cokernel P.2.1.f)) :
    nativeD5OriginalOldSameUEndDegreeTwoReverseQuotient K U P singletons pairs first
        (Submodule.Quotient.mk (p := nativeD5OriginalOldSameUEndDegreeTwoTopSectionBoundary K U P) z) =
      nativeD5OriginalOldSameUEndDegreeTwoSignedClassOfSection K U P singletons pairs z := rfl

#print axioms nativeD5OriginalOldSameUEndDegreeTwoReverseQuotient
#print axioms nativeD5OriginalOldSameUEnd_degreeTwoReverseQuotient_mk
end HigherReconstruction.D5ActualAffine
end
