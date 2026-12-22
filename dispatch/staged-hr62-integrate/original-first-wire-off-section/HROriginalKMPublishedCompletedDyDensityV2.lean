import HROriginalKMDensityByCover
import HROriginalKMPublishedCompletedSixAtlas
import HROriginalKMOriginalArcPivotDomain
import HROriginalKMOriginalArcSixthDomain
import D5ActualOriginalSixCompletedOffDyRegular
import HigherReconstruction.D5GeoRegularPair

/-! The exact original principal y-deviation open is dense both on
the completed base and on the independent completed original graph.
The same six-chart contraction and actual localization are used. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedOffDensity
open GenericDoubleRoot Weyl Singular
open HROriginalKMDensityByCover HROriginalPublishedIndependentCompleted HROriginalPublishedCompletedSixAtlas
open HROriginalKMSixCompletedContraction HROriginalKMSixCompletedGlueTriple HROriginalKMSixArcPairPrincipal
open HROriginalKMPivotArcPolynomial HROriginalKMSixthArcPolynomial HROriginalKMOriginalArcChartCompletedRings
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem originalSixArc_chart_domain : ∀ a : Option (Fin 5), IsDomain (firstArcTensor c (originalSixSurfaceWhole K a))
  | none => originalArcSixth_isDomain K c
  | some r => originalArcPivot_isDomain K c r

theorem originalCompletedTarget_Dy_dense :
    Dense (PrimeSpectrum.basicOpen (Local.dy c) : Set (PrimeSpectrum (Local.BaseRing c))) :=
  originalPrincipalOpen_dense_of_mul_injective (Local.dy c) (Local.pair c).cancel

theorem originalPublishedCompleted_Dy_on_chart (a : Option (Fin 5)) :
    (publishedCompletedSixIncl K c i hi a).base ⁻¹'
        ((publishedIndependentCompletedContraction K c i hi).base ⁻¹'
          (PrimeSpectrum.basicOpen (Local.dy c) : Set (PrimeSpectrum (Local.BaseRing c)))) =
      (PrimeSpectrum.basicOpen (completedTargetToSecondArcTensor c (originalSixSurfaceWhole K a) i hi
        (Local.dy c)) : Set (PrimeSpectrum (secondCompletedArcTensor c (originalSixSurfaceWhole K a) i hi))) := by
  ext x
  change (publishedIndependentCompletedContraction K c i hi).base
      ((publishedCompletedSixIncl K c i hi a).base x) ∈ PrimeSpectrum.basicOpen (Local.dy c) ↔ _
  rw [← Scheme.comp_base_apply, publishedCompletedSixIncl_reads_contraction]
  rfl

theorem originalPublishedCompleted_Dy_dense :
    Dense ((publishedIndependentCompletedContraction K c i hi).base ⁻¹'
      (PrimeSpectrum.basicOpen (Local.dy c) : Set (PrimeSpectrum (Local.BaseRing c)))) := by
  apply originalDensity_of_openCover (publishedCompletedSixCover K c i hi)
  intro a
  change Dense ((publishedCompletedSixIncl K c i hi a).base ⁻¹'
    ((publishedIndependentCompletedContraction K c i hi).base ⁻¹'
      (PrimeSpectrum.basicOpen (Local.dy c) : Set (PrimeSpectrum (Local.BaseRing c)))))
  rw [originalPublishedCompleted_Dy_on_chart]
  exact originalPrincipalOpen_dense_of_mul_injective
    (completedTargetToSecondArcTensor c (originalSixSurfaceWhole K a) i hi (Local.dy c))
    (originalSixCompletedOffDy_mul_injective c i hi a (originalSixArc_chart_domain K c a))

#print axioms originalSixArc_chart_domain
#print axioms originalCompletedTarget_Dy_dense
#print axioms originalPublishedCompleted_Dy_on_chart
#print axioms originalPublishedCompleted_Dy_dense
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedOffDensity
