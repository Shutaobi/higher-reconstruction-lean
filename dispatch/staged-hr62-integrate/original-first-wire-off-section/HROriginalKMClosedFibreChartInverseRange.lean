import HROriginalKMPublishedCompletedNamedFibrePair
import HROriginalKMRelativeOpenCoverRanges

/-! Exact inverse images in the actual published closed fibre,
not a proposed component picture. Any test ring point in one
named chart lies in another named chart exactly on that real
overlap denominator. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
open GenericDoubleRoot Weyl Singular
open HROriginalChartFieldFibre HROriginalKMOriginalFieldFibrePairs HROriginalKMPrincipalRingScheme
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMRelativeOpenCoverRanges
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem publishedCompletedClosedChart_preimage (a b : Option (Fin 5)) :
    (publishedCompletedNamedFibreChartIncl K c i hi (residue c) a).base ⁻¹'
      Set.range (publishedCompletedNamedFibreChartIncl K c i hi (residue c) b).base =
    (↑(PrimeSpectrum.basicOpen (originalSixFieldPairFstDen K c i hi (residue c) a b)) :
      Set (PrimeSpectrum (originalSixFieldWhole K c i hi (residue c) a))) := by
  letI := publishedCompletedNamedFibreChart_open K c i hi (residue c) b
  have h := range_real_left_pullback (publishedCompletedNamedFibrePair_isPullback K c i hi (residue c) a b)
  exact h.symm.trans (exactSpec_principalRange (originalSixFieldPairFst K c i hi (residue c) a b)
    (originalSixFieldPairFstDen K c i hi (residue c) a b)
    (originalSixFieldPairFstEquiv K c i hi (residue c) a b)
    (RingHom.ext (originalSixFieldPairFstEquiv_read K c i hi (residue c) a b)))

theorem publishedCompletedClosedChart_test_preimage {A : Type u} [CommRing A]
    (a b : Option (Fin 5)) (f : originalSixFieldWhole K c i hi (residue c) a →+* A) :
    (exactSpecMap f ≫ publishedCompletedNamedFibreChartIncl K c i hi (residue c) a).base ⁻¹'
      Set.range (publishedCompletedNamedFibreChartIncl K c i hi (residue c) b).base =
    (↑(PrimeSpectrum.basicOpen (f (originalSixFieldPairFstDen K c i hi (residue c) a b))) :
      Set (PrimeSpectrum A)) := by
  ext x
  change (publishedCompletedNamedFibreChartIncl K c i hi (residue c) a).base
      (PrimeSpectrum.comap f x) ∈ Set.range (publishedCompletedNamedFibreChartIncl K c i hi (residue c) b).base ↔ _
  have h := Set.ext_iff.mp (publishedCompletedClosedChart_preimage K c i hi a b) (PrimeSpectrum.comap f x)
  exact h

#print axioms publishedCompletedClosedChart_preimage
#print axioms publishedCompletedClosedChart_test_preimage
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
