import D5ActualOriginalCechTotTwoRepresentatives
import D5ActualOriginalOldSameUEndDegreeTwoTotAlphaBetaBoundary

/-! The two actual representatives from a single same-U witness give
one ordinary total class. The vertical input is the existing literal
negative Q₂ class, not an additional sign or alternate column. -/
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
variable (next : InjectivePresentation (cokernel P.2.2.f))
variable (V : (literalSixChartScheme K).Opens)

theorem nativeD5OriginalOldSameUEnd_degreeTwoTotAlphaBeta_class
    (c : NativeD5OriginalCechSectionSlots K
      (nativeActualMeetEndModuleSheaf
        ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U)) V 2)
    (hc : nativeD5OriginalCechSectionDifferential K
      (nativeActualMeetEndModuleSheaf
        ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U)) V 2 c = 0)
    (z : chartSections V (cokernel P.2.1.f))
    (r : nativeD5OriginalCechDegreeTwoRepresentsOn K P V z c) :
    let k := (P.secondCokernelTail next).firstCokernelSectionsIntoKernel (op V) (-z)
    nativeD5OriginalCechTotTwoClass K P next V
        (nativeD5OriginalCechTotBetaTwoCycle K P next V c hc) =
      nativeD5OriginalCechTotTwoClass K P next V
        (nativeD5OriginalCechTotAlphaTwoCycle K P next V k) := by
  let k := (P.secondCokernelTail next).firstCokernelSectionsIntoKernel (op V) (-z)
  let a := nativeD5OriginalCechTotAlphaTwoCycle K P next V k
  let b := nativeD5OriginalCechTotBetaTwoCycle K P next V c hc
  change nativeD5OriginalCechTotTwoClass K P next V b =
    nativeD5OriginalCechTotTwoClass K P next V a
  apply (nativeD5OriginalCechTotTwoClass_eq_iff_boundary K P next V a b).mpr
  change nativeD5OriginalCechTotBetaTwo K P V c -
    nativeD5OriginalCechTotAlphaTwo K P V k.val ∈
      Set.range (nativeD5OriginalCechTotDifferentialOne K P V)
  exact nativeD5OriginalOldSameUEnd_degreeTwoTotAlphaBeta_boundary K U P next V c z r

#print axioms nativeD5OriginalOldSameUEnd_degreeTwoTotAlphaBeta_class
end HigherReconstruction.D5ActualAffine
end
