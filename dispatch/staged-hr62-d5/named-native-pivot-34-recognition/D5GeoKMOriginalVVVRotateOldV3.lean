import D5GeoKMOriginalPivotScalarsDenseCompare
import D5GeoKMOriginalNativeVVVOverWire
import HROriginalKMSecondVAtlasRawTriple

/-! The original three pivot rotation is over the same literal
Wire.Surface because it reads the actual named pair's second and
first projections in that order. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
open CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry
open W4Universal UniversalResidual HROriginalSecondChartOriginalSurface
open HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixArcPairPrincipal
open OriginalRatioAmbient OriginalRatioAmbient.HROriginalSecondPivotUnion OriginalRatioAmbient.HROriginalSecondPivotBands
open OriginalRatioAmbient.HROriginalSecondVAtlasPairs OriginalRatioAmbient.HROriginalSecondVAtlasRawTriple
universe u
variable {K : Type u} [Field K] [CharZero K]

variable (K) (r s t : Fin 5)
theorem originalVVVRotate_over :
    (rawCycleRing K r s t).comp (originalVVVSurface K s t r) = originalVVVSurface K r s t := by
  apply RingHom.ext
  intro x
  apply localizedResidualSigma_injective K r (tripleBand r s t)
  change localizedResidualSigma K r (tripleBand r s t)
      (rawCycleRing K r s t (openSwitchedPivot K s (tripleBand s t r) (originalPivotSurfaceScalar K s x))) =
    localizedResidualSigma K r (tripleBand r s t)
      (openSwitchedPivot K r (tripleBand r s t) (originalPivotSurfaceScalar K r x))
  calc
    _ = localizedResidualSigma K s (tripleBand s t r)
          (openSwitchedPivot K s (tripleBand s t r) (originalPivotSurfaceScalar K s x)) :=
      rawCycleRing_dense K r s t _
    _ = residualDenseSigma K s (originalPivotSurfaceScalar K s x) :=
      localizedResidualSigma_read K s (tripleBand s t r) _
    _ = residualDenseSigma K r (originalPivotSurfaceScalar K r x) := originalPivotScalars_dense_eq K r s x
    _ = _ := (localizedResidualSigma_read K r (tripleBand r s t) _).symm

theorem originalVVVRotate_over_cat :
    CommRingCat.ofHom (originalVVVSurface K s t r) ≫ CommRingCat.ofHom (rawCycleRing K r s t) =
      CommRingCat.ofHom (originalVVVSurface K r s t) :=
  CommRingCat.hom_ext (originalVVVRotate_over K r s t)

theorem originalVVVRotate_old_cocycle :
    CommRingCat.ofHom (rawCycleRing K t r s) ≫ CommRingCat.ofHom (rawCycleRing K s t r) ≫
      CommRingCat.ofHom (rawCycleRing K r s t) = 𝟙 (CommRingCat.of (SwitchedPivot K r (tripleBand r s t))) :=
  CommRingCat.hom_ext (rawCycle_ring_cocycle K r s t)

#print axioms originalVVVRotate_over
#print axioms originalVVVRotate_over_cat
#print axioms originalVVVRotate_old_cocycle
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
