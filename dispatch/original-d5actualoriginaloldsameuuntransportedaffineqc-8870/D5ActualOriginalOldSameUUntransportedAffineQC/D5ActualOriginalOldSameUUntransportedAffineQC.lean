import D5ActualSchemeAffineQCFullSubcategory
import D5ActualMeetEndModuleSheafAffineQC
import D5ActualOriginalChosenMeetRetractsStacksInput

/-! Affine-principal quasi-coherence on the old graph Y itself,
for exactly U and its internal End coefficient, before transport
to the literal six scheme. These are the QC hypotheses in the
named affine dual computation and the old-cover Čech comparison. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas
universe u

variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)
variable (localRetracts : ∀ x : independentOldRawScheme K,
  ∃ (V : (independentOldRawScheme K).Opens) (_ : x ∈ V) (n : ℕ),
    Nonempty (NativeActualMeetFiniteStructureRetract U V (Fin n)))
include localRetracts

theorem nativeD5OriginalOldSameU_untransported_affineQC :
    nativeActualAffineQC (independentOldRawScheme K) U :=
  nativeActualAffineQC_of_pointwiseSplit
    (nativeD5OriginalOldChosenPointwise_of_meetRetracts K U localRetracts)

theorem nativeD5OriginalOldSameUEnd_untransported_affineQC :
    nativeActualAffineQC (independentOldRawScheme K) (nativeActualMeetEndModuleSheaf U) :=
  nativeActualMeetEndModuleSheaf_affineQC_of_pointwise U
    (nativeD5OriginalOldChosenPointwise_of_meetRetracts K U localRetracts)

#print axioms nativeD5OriginalOldSameU_untransported_affineQC
#print axioms nativeD5OriginalOldSameUEnd_untransported_affineQC
end HigherReconstruction.D5ActualAffine
end
