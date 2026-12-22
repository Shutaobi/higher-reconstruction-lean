import D5GeoKMOriginalVVVScalarRead
import D5GeoKMOriginalVVVRotateChartValues
import D5GeoKMOriginalPivotScalarsDenseCompare

/-! Value-by-value original scalar rotation. The pre-existing
source and target scalar reads are explicit and no definitional
comparison crosses a nested RingHom.comp. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
open CategoryTheory CategoryTheory.Limits
open W4Universal UniversalResidual HROriginalSecondChartOriginalSurface
open OriginalRatioAmbient OriginalRatioAmbient.HROriginalSecondPivotBands OriginalRatioAmbient.HROriginalSecondVAtlasRawTriple
universe u
variable (K : Type u) [Field K] [CharZero K] (r s t : Fin 5)

theorem originalVVVRotate_over_value (x : HROriginalWireBase.Surface K) :
    rawCycleRing K r s t (originalVVVSurface K s t r x) = originalVVVSurface K r s t x := by
  calc
    _ = rawCycleRing K r s t (openSwitchedPivot K s (tripleBand s t r) (originalPivotSurfaceScalar K s x)) :=
      congrArg (rawCycleRing K r s t) (originalVVVSurface_read K s t r x)
    _ = openSwitchedPivot K r (tripleBand r s t) (originalPivotSurfaceScalar K r x) :=
      originalVVVRotate_chart_values K r s t (originalPivotSurfaceScalar K s x) (originalPivotSurfaceScalar K r x)
        (originalPivotScalars_dense_eq K r s x)
    _ = _ := (originalVVVSurface_read K r s t x).symm

#print axioms originalVVVRotate_over_value
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
