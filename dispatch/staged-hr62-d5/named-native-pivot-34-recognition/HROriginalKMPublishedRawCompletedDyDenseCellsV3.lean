import HROriginalKMPublishedCompletedRawFiveGenerators
import HROriginalKMPublishedRawFrameCompletedAtlas
import HROriginalKMPublishedCompletedDyDensity

/-! Restrict the known original dense principal open D(dy) to each
of the 2×16 actual independently completed graph charts. The
denominator is read by the literal original contraction map. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
open W4Universal UniversalResidual
open GenericDoubleRoot Weyl Singular
open HROriginalRawFiveGenerators HROriginalKMRawAllExactPullbacks
open HROriginalPublishedRawFrameCompletedSpec HROriginalPublishedRawFrameCompletedAtlas
open HROriginalPublishedIndependentCompleted HROriginalPublishedOffDensity
open HROriginalKMOriginalArcChartCompletedRings
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

def publishedRawCompletedDyDen (a : OriginalPublishedFrameIndex) :
    originalCompletedFiveChartRing K c i hi a :=
  rawOriginalCompletedFiveRead K c i hi a (MvPolynomial.C (Local.dy c))

theorem publishedCompletedRawDy_on_actual_chart (a : OriginalPublishedFrameIndex) :
    (publishedRawFrameCompletedIncl K c i hi a).base ⁻¹'
      ((publishedIndependentCompletedContraction K c i hi).base ⁻¹'
        (PrimeSpectrum.basicOpen (Local.dy c) : Set (PrimeSpectrum (Local.BaseRing c)))) =
      (PrimeSpectrum.basicOpen (publishedRawCompletedDyDen K c i hi a) :
        Set (PrimeSpectrum (originalCompletedFiveChartRing K c i hi a))) := by
  ext x
  change (publishedIndependentCompletedContraction K c i hi).base
      ((publishedRawFrameCompletedIncl K c i hi a).base x) ∈ PrimeSpectrum.basicOpen (Local.dy c) ↔ _
  rw [← Scheme.comp_base_apply, publishedRawFrameCompletedIncl_reads_target,
    publishedRawCompletedDyDen, rawOriginalCompletedFiveRead_C]
  rfl

theorem publishedCompletedRawDy_dense_actual_chart (a : OriginalPublishedFrameIndex) :
    Dense (PrimeSpectrum.basicOpen (publishedRawCompletedDyDen K c i hi a) :
      Set (PrimeSpectrum (originalCompletedFiveChartRing K c i hi a))) := by
  letI := publishedRawFrameCompletedIncl_open K c i hi a
  rw [← publishedCompletedRawDy_on_actual_chart K c i hi a]
  exact (originalPublishedCompleted_Dy_dense K c i hi).preimage
    (Scheme.Hom.isOpenEmbedding (publishedRawFrameCompletedIncl K c i hi a)).isOpenMap

#print axioms publishedCompletedRawDy_on_actual_chart
#print axioms publishedCompletedRawDy_dense_actual_chart
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
