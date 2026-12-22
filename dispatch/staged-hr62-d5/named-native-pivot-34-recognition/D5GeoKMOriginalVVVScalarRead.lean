import D5GeoKMOriginalNativeVVVOverWire

/-! Literal pointwise read of the existing original Wire scalar
on three residual pivots, before applying its rotation. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
open CategoryTheory CategoryTheory.Limits
open W4Universal UniversalResidual HROriginalSecondChartOriginalSurface
open OriginalRatioAmbient OriginalRatioAmbient.HROriginalSecondPivotBands
universe u
variable (K : Type u) [Field K] [CharZero K] (r s t : Fin 5)

theorem originalVVVSurface_read (x : HROriginalWireBase.Surface K) :
    originalVVVSurface K r s t x =
      openSwitchedPivot K r (tripleBand r s t) (originalPivotSurfaceScalar K r x) :=
  rfl

#print axioms originalVVVSurface_read
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
