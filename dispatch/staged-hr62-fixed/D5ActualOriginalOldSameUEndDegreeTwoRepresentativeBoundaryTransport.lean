import D5ActualOriginalOldSameUEndDegreeTwoRepresentation
import D5ActualOriginalOldSameUEndDegreeTwoForwardBoundaryShift
import D5ActualOriginalOldSameUEndDegreeTwoForwardSameCycleDifference

/-! Transport two forward representatives across a genuine Čech
boundary of the same original End. The δe correction keeps the
zero-cochain and second-cokernel section fixed before taking the
difference at a common cycle. -/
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

theorem nativeD5OriginalOldSameUEnd_degreeTwoSectionBoundary_of_cocycleBoundary
    (c c' : NativeD5OriginalCechSectionSlots K
      (nativeActualMeetEndModuleSheaf
        ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U)) V 2)
    (e : NativeD5OriginalCechSectionSlots K
      (nativeActualMeetEndModuleSheaf
        ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U)) V 1)
    (z z' : chartSections V (cokernel P.2.1.f))
    (rowExact : Function.Exact (nativeD5OriginalCechSectionDifferential K P.1.J V 0)
      (nativeD5OriginalCechSectionDifferential K P.1.J V 1))
    (hc : nativeD5OriginalCechSectionDifferential K
      (nativeActualMeetEndModuleSheaf
        ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U)) V 1 e = c' - c)
    (hz : nativeD5OriginalCechDegreeTwoRepresentsOn K P V z c)
    (hz' : nativeD5OriginalCechDegreeTwoRepresentsOn K P V z' c') :
    ∃ s : chartSections V P.2.1.J,
      ((cokernel.π P.2.1.f).val.app (op V) s : chartSections V (cokernel P.2.1.f)) = z' - z := by
  unfold nativeD5OriginalCechDegreeTwoRepresentsOn at hz hz'
  obtain ⟨a, b, hq, ha, hb⟩ := hz
  obtain ⟨a', b', hq', ha', hb'⟩ := hz'
  let b₀ : NativeD5OriginalCechSectionSlots K P.1.J V 1 :=
    b + nativeD5OriginalCechCochainsOnMorphism K P.1.f V 1 e
  have hshift := nativeD5OriginalOldSameUEnd_degreeTwoForwardPrimitive_boundaryShift
    K U P V c c' e b hb hc
  have hB : nativeD5OriginalCechSectionDifferential K P.1.J V 1 b' =
      nativeD5OriginalCechSectionDifferential K P.1.J V 1 b₀ :=
    hb'.trans hshift.1.symm
  have hA : nativeD5OriginalCechSectionDifferential K P.2.1.J V 0 a =
      nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 1 b₀ :=
    ha.trans hshift.2.symm
  exact nativeD5OriginalOldSameUEnd_degreeTwoForwardSameCycleDifference K U P V
    b₀ b' a a' z z' rowExact hB hA ha' hq hq'

#print axioms nativeD5OriginalOldSameUEnd_degreeTwoSectionBoundary_of_cocycleBoundary
end HigherReconstruction.D5ActualAffine
end
