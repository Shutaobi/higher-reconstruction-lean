import D5ActualMeetFunctionalFixedBlock
import D5ActualOriginalOldKarMeetComplementFrame
import D5ActualMeetFiniteStructureChartRetract

/-! The genuine O × U used for the old dual has actual local retracts
from the same old U. The product decomposition is the identity of
that product; it does not identify arbitrary U with a selected Pvb. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (U : (independentOldRawScheme K).Modules)

theorem nativeD5OriginalOldSameUFunctionalBlock_pointwise
    (localRetracts : ∀ x : independentOldRawScheme K,
      ∃ (W : (independentOldRawScheme K).Opens) (_ : x ∈ W) (r : ℕ),
        Nonempty (NativeActualMeetFiniteStructureRetract U W (Fin r))) :
    NativeActualTPointwiseSplit (nativeActualFunctionalBlockAmbient U)
      (⊤ : (independentOldRawScheme K).Opens) := by
  apply nativeActualPointwiseSplit_of_meetRetracts
  intro x _
  obtain ⟨W, hx, r, ⟨P⟩⟩ := localRetracts x
  exact ⟨W, le_top, hx, r + 1,
    ⟨nativeD5OriginalOldKarMeetRetractOfDecomposition K W
      (Iso.refl (nativeActualFunctionalBlockAmbient U)) P⟩⟩

#print axioms nativeD5OriginalOldSameUFunctionalBlock_pointwise
end HigherReconstruction.D5ActualAffine
end
