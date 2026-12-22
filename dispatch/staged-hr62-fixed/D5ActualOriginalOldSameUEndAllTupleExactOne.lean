import D5ActualOriginalEndCechOrderedExactOne
import D5ActualOriginalCechAllTupleExactOneTransfer
import D5ActualOriginalOldSameUEndDegreeOneFromKarmazyn

/-! One-degree exactness on the actual all-tuple End complex of
the original transported bundle. The condition is still ordinary
same-U self-extension splitting, not a derived or Čech conclusion
taken as input. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem nativeD5OriginalOldSameUEnd_allTupleExactOne_of_oldSplitting
    (U : (independentOldRawScheme K).Modules)
    (oldSplit : ∀ S : NativeActualModuleSelfExtension U, S.Splits) :
    let T := (nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U
    Function.Exact (nativeD5OriginalEndCechAllTupleDifferential K T 0)
      (nativeD5OriginalEndCechAllTupleDifferential K T 1) := by
  let T := (nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U
  have nativeExact : Function.Exact (nativeD5OriginalEndSheafTopDifferential K T 0)
      (nativeD5OriginalEndSheafTopDifferential K T 1) :=
    nativeD5OriginalOldSameUEnd_degreeOneExact_of_Karmazyn_Theorem_3_3_1 K U oldSplit
  exact nativeD5OriginalEndCechAllTupleExactOne_of_ordered K T
    (nativeD5OriginalEndCechOrderedExactOne_of_native K T nativeExact)

#print axioms nativeD5OriginalOldSameUEnd_allTupleExactOne_of_oldSplitting
end HigherReconstruction.D5ActualAffine
end
