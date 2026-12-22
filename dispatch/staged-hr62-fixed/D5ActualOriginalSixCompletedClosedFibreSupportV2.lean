import D5ActualTargetClosedOrigin
import D5ActualSpecMaximalFibreSupport
import HROriginalKMSixCompletedContraction

/-! Over each literal completed affine chart, the inverse support
of the actual completed closed point is exactly the extension of
the original four-coordinate ideal. The related t=0 support is
read separately with its genuine time scalar. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open GenericDoubleRoot Weyl Singular
open HROriginalKMSixCompletedGlued HROriginalKMSixCompletedGlueTriple HROriginalKMSixCompletedContraction
open HROriginalKMSixChartSurfaceRingDiagram HROriginalKMOriginalArcChartCompletedRings HROriginalKMSixArcPairPrincipal
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

abbrev NativeD5ActualCompletedChartRing (a : Option (Fin 5)) :=
  secondCompletedArcTensor c (originalSixSurfaceWhole K a) i hi

abbrev nativeD5ActualCompletedChartContractionRingHom (a : Option (Fin 5)) :
    Local.BaseRing c →+* NativeD5ActualCompletedChartRing K c i hi a :=
  completedTargetToSecondArcTensor c (originalSixSurfaceWhole K a) i hi

theorem nativeD5ActualCompletedChartContractionPoint (a : Option (Fin 5))
    (x : PrimeSpectrum (NativeD5ActualCompletedChartRing K c i hi a)) :
    (originalSixCompletedContraction K c i hi).base ((originalSixCompletedIncl K c i hi a).base x) =
      PrimeSpectrum.comap (nativeD5ActualCompletedChartContractionRingHom K c i hi a) x := by
  have h := congrArg (fun f : completedSixChart K c i hi a ⟶ Spec (CommRingCat.of (Local.BaseRing c)) =>
    f.base x) (originalSixCompletedContraction_reads K c i hi a)
  rw [Scheme.comp_base_apply] at h
  exact h

theorem nativeD5ActualCompletedChartClosedFibre_iff (a : Option (Fin 5))
    (x : PrimeSpectrum (NativeD5ActualCompletedChartRing K c i hi a)) :
    (originalSixCompletedContraction K c i hi).base ((originalSixCompletedIncl K c i hi a).base x) =
      nativeActualCompletedClosedOrigin c ↔
        Ideal.map (nativeD5ActualCompletedChartContractionRingHom K c i hi a) (maximal c) ≤ x.asIdeal := by
  rw [nativeD5ActualCompletedChartContractionPoint]
  exact nativeActualSpec_comap_eq_maximal_iff _ x (germ_maximal c)

theorem nativeD5ActualCompletedChart_time_zero_iff (a : Option (Fin 5))
    (x : PrimeSpectrum (NativeD5ActualCompletedChartRing K c i hi a)) :
    Local.time c ∈ ((originalSixCompletedContraction K c i hi).base
        ((originalSixCompletedIncl K c i hi a).base x)).asIdeal ↔
      nativeD5ActualCompletedChartContractionRingHom K c i hi a (Local.time c) ∈ x.asIdeal := by
  rw [nativeD5ActualCompletedChartContractionPoint]
  rfl

#print axioms nativeD5ActualCompletedChartContractionPoint
#print axioms nativeD5ActualCompletedChartClosedFibre_iff
#print axioms nativeD5ActualCompletedChart_time_zero_iff
end HigherReconstruction.D5ActualAffine
end
