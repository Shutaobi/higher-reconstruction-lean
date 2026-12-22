import D5ActualSchemeAffineQCFullSubcategory
import D5ActualOriginalChosenMeetRetractsStacksInput

/-! Quasi-coherence of the specified source bundle itself, as
needed for VdB H¹(U), as distinct from the already checked End
sheaf. Every localization is the actual original principal one. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas
universe u

theorem nativeD5OriginalOldSameU_affineQC_of_oldMeetRetracts
    (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)
    (localRetracts : ∀ x : independentOldRawScheme K,
      ∃ (W : (independentOldRawScheme K).Opens) (_ : x ∈ W) (r : ℕ),
        Nonempty (NativeActualMeetFiniteStructureRetract U W (Fin r))) :
    nativeActualAffineQC (literalSixChartScheme K) (nativeD5OriginalChosenBundleOnLiteralSix K U) :=
  nativeActualAffineQC_of_pointwiseSplit
    (nativeD5OriginalChosenPointwise_of_oldMeetRetracts K U localRetracts)

#print axioms nativeD5OriginalOldSameU_affineQC_of_oldMeetRetracts
end HigherReconstruction.D5ActualAffine
end
