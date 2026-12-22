import D5GeoKMOriginalNativeVVVOverWire
import D5GeoKMOriginalVVVRotateChartValues
import D5GeoKMOriginalPivotScalarsDenseCompare

/-! The exact old triple rotation is over the original contraction
target on actual chart values. A separate categorical term upgrades
the value read to a morphism equation without unfolding compositions. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
open CategoryTheory CategoryTheory.Limits
open W4Universal UniversalResidual HROriginalSecondChartOriginalSurface
open OriginalRatioAmbient OriginalRatioAmbient.HROriginalSecondPivotBands OriginalRatioAmbient.HROriginalSecondVAtlasRawTriple
universe u
variable (K : Type u) [Field K] [CharZero K] (r s t : Fin 5)

theorem originalVVVRotate_over_value (x : HROriginalWireBase.Surface K) :
    rawCycleRing K r s t (originalVVVSurface K s t r x) = originalVVVSurface K r s t x :=
  originalVVVRotate_chart_values K r s t (originalPivotSurfaceScalar K s x) (originalPivotSurfaceScalar K r x)
    (originalPivotScalars_dense_eq K r s x)

theorem originalVVVRotate_over_cat :
    CommRingCat.ofHom (originalVVVSurface K s t r) ≫ CommRingCat.ofHom (rawCycleRing K r s t) =
      CommRingCat.ofHom (originalVVVSurface K r s t) :=
  CommRingCat.hom_ext (RingHom.ext (originalVVVRotate_over_value K r s t))

theorem originalVVVRotate_old_cocycle :
    CommRingCat.ofHom (rawCycleRing K t r s) ≫ CommRingCat.ofHom (rawCycleRing K s t r) ≫
      CommRingCat.ofHom (rawCycleRing K r s t) = 𝟙 (CommRingCat.of (SwitchedPivot K r (tripleBand r s t))) :=
  CommRingCat.hom_ext (rawCycle_ring_cocycle K r s t)

#print axioms originalVVVRotate_over_value
#print axioms originalVVVRotate_over_cat
#print axioms originalVVVRotate_old_cocycle
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
