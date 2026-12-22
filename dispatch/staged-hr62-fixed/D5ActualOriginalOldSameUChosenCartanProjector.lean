import D5ActualOriginalOldSameUChosenCartanEndAlgEquiv
import D5ActualOriginalOldSameUProjectorTransport

/-! The native Cartan-algebra comparison sends the literal old
marked projector to the actual transported split's projector.
There is no assumption of a CBH presentation on either End ring. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMNamedSixFaithfulTarget
open HROriginalKMRawWholeDenseAgreement
universe u
variable (K : Type u) [Field K] [CharZero K]

variable {U : (independentOldRawScheme K).Modules}

theorem nativeD5OriginalOldSameUChosenCartanEndAlgEquiv_projector
    (j : nativeStructureModule (independentOldRawScheme K) ⟶ U)
    (p : U ⟶ nativeStructureModule (independentOldRawScheme K)) :
    nativeD5OriginalOldSameUChosenCartanEndAlgEquiv K U (p ≫ j) =
      nativeD5OriginalOldSameUTransportedProjection K p ≫
        nativeD5OriginalOldSameUTransportedUnit K j :=
  (nativeD5OriginalOldSameUChosenCartanEndAlgEquiv_apply K U (p ≫ j)).trans
    (nativeD5OriginalOldSameUTransported_projector K j p).symm

#print axioms nativeD5OriginalOldSameUChosenCartanEndAlgEquiv_projector
end HigherReconstruction.D5ActualAffine
end
