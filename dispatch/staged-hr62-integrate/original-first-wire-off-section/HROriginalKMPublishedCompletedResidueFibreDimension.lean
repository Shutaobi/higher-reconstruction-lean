import HROriginalKMPublishedCompletedResidueFibre
import HROriginalKMPublishedCompletedFieldFibreDimension

/-! Apply the checked full fibre theorem to each literal residue point
of the independent completed contraction, with its own residue field. -/
open AlgebraicGeometry
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
open GenericDoubleRoot Weyl Singular HROriginalKMOpenCoverDimension
open HigherReconstruction.D5Contact.Formal.Geometry.Height
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
variable (x : PrimeSpectrum (Local.BaseRing c))

theorem publishedCompletedResidueFibre_noTwo
    (dim₂ : ActualPolynomialFibreDimensionTwo (OriginalCompletedResidueField c x)) :
    NoTwoStrictSpecializations (publishedCompletedResidueFibre K c i hi x) :=
  publishedCompletedFieldFibre_noTwo K c i hi (originalCompletedResidueRead c x) dim₂

#print axioms publishedCompletedResidueFibre_noTwo
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
