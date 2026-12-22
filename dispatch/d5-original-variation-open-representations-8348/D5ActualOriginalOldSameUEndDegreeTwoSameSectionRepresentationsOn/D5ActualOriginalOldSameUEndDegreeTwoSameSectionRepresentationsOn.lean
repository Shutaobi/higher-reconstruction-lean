import D5ActualOriginalOldSameUEndDegreeTwoRepresentation
import D5ActualOriginalOldSameUEndDegreeTwoSameSectionChoices

/-! Unpack two representations of the same literal second-cokernel
section over a variable original open and apply the existing actual
difference theorem. No top carrier or quotient is reduced. -/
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

theorem nativeD5OriginalOldSameUEnd_degreeTwoSameSectionRepresentationsOn
    (z : chartSections V (cokernel P.2.1.f))
    (c c' : NativeD5OriginalCechSectionSlots K
      (nativeActualMeetEndModuleSheaf
        ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U)) V 2)
    (first : NativeD5OriginalCechLocalSectionSurjective K V (cokernel.π P.1.f) 0)
    (hx : nativeD5OriginalCechDegreeTwoRepresentsOn K P V z c)
    (hy : nativeD5OriginalCechDegreeTwoRepresentsOn K P V z c') :
    ∃ e : NativeD5OriginalCechSectionSlots K
      (nativeActualMeetEndModuleSheaf
        ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U)) V 1,
      nativeD5OriginalCechSectionDifferential K
        (nativeActualMeetEndModuleSheaf
          ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U)) V 1 e = c' - c := by
  unfold nativeD5OriginalCechDegreeTwoRepresentsOn at hx hy
  obtain ⟨a, b, hq, hd, hj⟩ := hx
  obtain ⟨a', b', hq', hd', hj'⟩ := hy
  exact nativeD5OriginalOldSameUEnd_degreeTwoSameSectionChoices K U P V
    z a a' b b' c c' first hq hq' hd hd' hj hj'

#print axioms nativeD5OriginalOldSameUEnd_degreeTwoSameSectionRepresentationsOn
end HigherReconstruction.D5ActualAffine
end
