import D5ActualOriginalOldSameUEndDegreeTwoChosenSignedCycle
import D5ActualOriginalOldSameUEndDegreeTwoNegativeRepresentativeTranslate
import D5ActualOriginalOldSameUEndDegreeTwoSameSectionChoices

/-! On the actual top section carrier the chosen signed class depends
only on the second cokernel section modulo the image of q₁. This uses
the actual translated augmentation and the actual boundary e for the
two choices over the same section. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
universe u
variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)
local notation "T₀" => nativeD5OriginalOldSameUEndTopBundleTwo K U

variable (P : NativeActualModuleInjectiveCokernelColumn (nativeActualMeetEndModuleSheaf T₀))
variable (singletons : NativeD5OriginalCechTopLocalSectionSurjective K (cokernel.π P.2.1.f) 0)
variable (pairs : NativeD5OriginalCechTopLocalSectionSurjective K (cokernel.π P.1.f) 1)
variable (first : NativeD5OriginalCechTopLocalSectionSurjective K (cokernel.π P.1.f) 0)

theorem nativeD5OriginalOldSameUEnd_degreeTwoSignedClass_eq_of_sectionBoundary
    (z z' : chartSections ⊤ (cokernel P.2.1.f)) (s : chartSections ⊤ P.2.1.J)
    (hs : ((cokernel.π P.2.1.f).val.app (op (⊤ : (literalSixChartScheme K).Opens)) s :
      chartSections ⊤ (cokernel P.2.1.f)) = z - z') :
    nativeD5OriginalOldSameUEndDegreeTwoSignedClassOfSection K U P singletons pairs z =
      nativeD5OriginalOldSameUEndDegreeTwoSignedClassOfSection K U P singletons pairs z' := by
  let x := nativeD5OriginalOldSameUEndDegreeTwoChosenSignedCycle K U P singletons pairs z
  let y := nativeD5OriginalOldSameUEndDegreeTwoChosenSignedCycle K U P singletons pairs z'
  have hx : nativeD5OriginalOldSameUEndDegreeTwoRepresents K U P (-z) x :=
    nativeD5OriginalOldSameUEnd_degreeTwoChosenSignedCycle_spec K U P singletons pairs z
  have hy : nativeD5OriginalOldSameUEndDegreeTwoRepresents K U P (-z') y :=
    nativeD5OriginalOldSameUEnd_degreeTwoChosenSignedCycle_spec K U P singletons pairs z'
  obtain ⟨a, b, ha, hb, hc⟩ := hx
  obtain ⟨a', b', ha', hb', hc'⟩ := hy
  let q := nativeD5OriginalCechSectionAugmentation K P.2.1.J ⊤ s
  have hshift := nativeD5OriginalOldSameUEnd_degreeTwoNegativeRepresentativeTranslate
    K U P ⊤ z z' a s hs ha
  have e := nativeD5OriginalOldSameUEnd_degreeTwoSameSectionChoices K U P ⊤
    (-z') (a + q) a' b b' x.val y.val first
    hshift.1 ha' (hshift.2.trans hb) hb' hc hc'
  obtain ⟨w, hw⟩ := e
  exact (nativeD5OriginalEndCechTopCohTwoClass_eq_of_boundary K T₀ x y w hw).symm

#print axioms nativeD5OriginalOldSameUEnd_degreeTwoSignedClass_eq_of_sectionBoundary
end HigherReconstruction.D5ActualAffine
end
