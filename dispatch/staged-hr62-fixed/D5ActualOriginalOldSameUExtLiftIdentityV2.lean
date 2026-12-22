import D5ActualOriginalOldSameUExtSplitTransport
import D5ActualOriginalSameUExtOrdinaryExactSequence

/-! The global map lifting the identity on the same chosen module.
For each closed native cocycle the ordinary exact sequence is the
verified twisted kernel, with its literal quotient. The separate
old self-extension splitting input belongs to the selected old U
(Karmazyn, Theorem 3.3(1)), not to the native Čech differential. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (U : (independentOldRawScheme K).Modules)
local notation "T₀" => NativeD5NamedOldGraphInput.nativeChosenBundle (nativeD5IndependentOldActualGraphInput K) U

theorem nativeD5OriginalOldSameUExt_id_lift_of_Karmazyn_Theorem_3_3_1
    (oldSplit : ∀ S : NativeActualModuleSelfExtension U, S.Splits)
    (c : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T₀) ⊤ 1)
    (hc : nativeD5OriginalEndSheafTopDifferential K T₀ 1 c = 0) :
    ∃ j : T₀ ⟶ nativeD5OriginalSameUExtTwistedKernel K T₀ c,
      j ≫ nativeD5OriginalSameUExtQuotient K T₀ c = 𝟙 T₀ := by
  let S : NativeActualModuleSelfExtension T₀ :=
    nativeD5OriginalSameUExtOrdinaryExactSequence K T₀ c hc
  change S.Splits
  exact nativeD5OriginalOldSameUExt_splits_of_actualOldSplitting K U oldSplit S

#print axioms nativeD5OriginalOldSameUExt_id_lift_of_Karmazyn_Theorem_3_3_1
end HigherReconstruction.D5ActualAffine
end
