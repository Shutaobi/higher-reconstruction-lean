import D5ActualOriginalSixArcDiskInjective
import D5ActualOriginalCompletedTimeRegular
import HROriginalKMPublishedCompletedDyDensity

/-! Literal time is a nonzero-divisor on each of the six actual
completed chart rings. The source arc is the same polynomial/principal
chart with injective disk, and the actual original contraction
completion is flat. No completed chart domain is assumed. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5ActualAffine
open GenericDoubleRoot Weyl Singular
open HROriginalKMSixArcPairPrincipal HROriginalKMOriginalArcChartCompletedRings
open HROriginalKMOriginalWireArcScalarSquare HROriginalKMActualOriginalCompletionFlat
open HROriginalPublishedOffDensity HROriginalKMArcManuscriptCoordinates
open scoped TensorProduct
universe u
variable {K : Type u} [Field K] [CharZero K]

theorem originalSixCompletedTime_mul_injective
    (c i : K) (hi : i ^ 2 = -1) (a : Option (Fin 5)) :
    Function.Injective (fun x : secondCompletedArcTensor c (originalSixSurfaceWhole K a) i hi =>
      completedTargetToSecondArcTensor c (originalSixSurfaceWhole K a) i hi (Local.time c) * x) := by
  let E := firstArcTensor c (originalSixSurfaceWhole K a)
  let z : Surface c := affineArcFromDisk c (PowerSeries.X : Base K)
  letI : IsDomain E := originalSixArc_chart_domain K c i hi a
  letI : Algebra (Surface c) E := chartAffineContractionAlgebra c (originalSixSurfaceWhole K a) i hi
  letI : Algebra (Surface c) (Local.BaseRing c) := completedOriginalTargetAlgebra c
  letI : Module.Flat (Surface c) (Local.BaseRing c) := actualOriginalSurfaceCompletionFlat c
  have nonzero : algebraMap (Surface c) E z ≠ 0 :=
    originalSixArc_surfaceTime_ne_zero c i hi a
  have hArc : Function.Injective (fun x : E => z • x) := by
    change Function.Injective (fun x : E => algebraMap (Surface c) E z * x)
    exact fun _ _ h => mul_left_cancel₀ nonzero h
  have h := actualScalar_injective_after_flat_tensor (D := Surface c) (R := Local.BaseRing c)
    (A := E) z hArc
  have read : algebraMap (Surface c) (Local.BaseRing c) z = Local.time c :=
    actualOriginalCompletedTime_reads_disk c
  rw [read] at h
  intro x y e
  apply h
  change ((Local.time c : Local.BaseRing c) ⊗ₜ[Surface c] (1 : E)) * x =
    ((Local.time c : Local.BaseRing c) ⊗ₜ[Surface c] (1 : E)) * y at e
  rw [actualTensor_tmul_one_mul_eq_leftScalar, actualTensor_tmul_one_mul_eq_leftScalar] at e
  exact e

#print axioms originalSixCompletedTime_mul_injective
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
