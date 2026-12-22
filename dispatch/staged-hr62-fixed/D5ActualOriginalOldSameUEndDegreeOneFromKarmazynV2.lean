import D5ActualOriginalOldSameUExtSplitTransport
import D5ActualOriginalSameUExtOrdinaryExactSequence
import D5ActualOriginalSameUExtSplitRecoversCoboundary

/-! Degree one on the literal old chosen bundle. The separate
named input is ordinary Yoneda self-extension splitting for
that very original U (Karmazyn, Theorem 3.3(1), projectivity in
the original ⁰Per heart). It is not an exactness/cohomology
hypothesis on the native complex and does not assert any higher
degree comparison. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem nativeD5OriginalOldSameUEnd_degreeOneExact_of_Karmazyn_Theorem_3_3_1
    (U : (independentOldRawScheme K).Modules)
    (sameOldKarmazynProjective : ∀ S : NativeActualModuleSelfExtension U, S.Splits) :
    let T := (nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U
    Function.Exact (nativeD5OriginalEndSheafTopDifferential K T 0)
      (nativeD5OriginalEndSheafTopDifferential K T 1) := by
  let T := (nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U
  change Function.Exact (nativeD5OriginalEndSheafTopDifferential K T 0)
    (nativeD5OriginalEndSheafTopDifferential K T 1)
  intro c
  constructor
  · intro hc
    let S := nativeD5OriginalSameUExtOrdinaryExactSequence K T c hc
    obtain ⟨j, hj⟩ := nativeD5OriginalOldSameUExt_splits_of_actualOldSplitting K U sameOldKarmazynProjective S
    exact nativeD5OriginalSameUExt_coboundary_of_actualSplitting K T c j hj
  · rintro ⟨b, rfl⟩
    exact DFunLike.congr_fun
      (nativeD5OriginalCechSectionDifferential_square K (nativeActualMeetEndModuleSheaf T) ⊤ 0) b

#print axioms nativeD5OriginalOldSameUEnd_degreeOneExact_of_Karmazyn_Theorem_3_3_1
end HigherReconstruction.D5ActualAffine
end
