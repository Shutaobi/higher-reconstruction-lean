import HROriginalKMIndependentOldRawIso
import HROriginalKMIndependentOldRawWireOverPolynomial
import D5ActualOriginalRawChosenEndCartanAmbient

/-! The previously explicit graph inputs are now discharged by the
separately glued old 32-chart scheme itself. The chosen U is any
specified bundle on that independently constructed scheme; it is
not manufactured from the native six-chart bundle. The comparison
uses exactly the already verified isomorphism and wire projection. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcManuscriptCoordinates
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5ActualAffine
open GenericDoubleRoot Weyl Singular ChartLift Cech
open KMOverlap.UniversalSixth
open KMOverlap.UniversalSixth.HROriginalKMOriginalCartanBase
open HROriginalKMIndependentOldRawAtlas HROriginalSecondSixthGlue HROriginalKMNamedSixFaithfulTarget
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem nativeD5IndependentOldRaw_exact_chosen_iso :
    nativeD5OriginalRawChosenBundleIso (independentOldRawClosureCandidate K) (independentOldRawDense K)
      (independentOldRawDense_same_ambient K) (independentOldRawCandidateDense_faithful K) =
    nativeToIndependentOldRawIso K := rfl

abbrev nativeD5IndependentOldTransportedBundle (U : (independentOldRawScheme K).Modules) :
    (literalSixChartScheme K).Modules :=
  (nativeActualBundleTransportAlongIso (nativeToIndependentOldRawIso K)).obj U

def nativeD5IndependentOldChosenAmbientEnd (U : (independentOldRawScheme K).Modules) (i₀ : K) :=
  nativeD5OriginalRawChosenAmbientEndAlgEquiv (independentOldRawClosureCandidate K) (independentOldRawDense K)
    (independentOldRawDense_same_ambient K) (independentOldRawCandidateDense_faithful K)
    (independentOldRawWireProjection K) (independentOldRawWireProjection_over_polynomial K) U i₀

def nativeD5IndependentOldChosenCartanEnd (U : (independentOldRawScheme K).Modules) :=
  nativeD5OriginalRawChosenCartanEndAlgEquiv (independentOldRawClosureCandidate K) (independentOldRawDense K)
    (independentOldRawDense_same_ambient K) (independentOldRawCandidateDense_faithful K)
    (independentOldRawWireProjection K) (independentOldRawWireProjection_over_polynomial K) U

theorem nativeD5IndependentOldChosenAmbientEnd_reads (U : (independentOldRawScheme K).Modules) (i₀ : K) (x : End U) :
    nativeD5IndependentOldChosenAmbientEnd K U i₀ x =
      (nativeActualBundleTransportAlongIso (nativeToIndependentOldRawIso K)).map x := rfl

#print axioms nativeD5IndependentOldRaw_exact_chosen_iso
#print axioms nativeD5IndependentOldChosenAmbientEnd
#print axioms nativeD5IndependentOldChosenCartanEnd
#print axioms nativeD5IndependentOldChosenAmbientEnd_reads
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcManuscriptCoordinates
end
