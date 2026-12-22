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
  change rawCycleRing K r s t (openSwitchedPivot K s (tripleBand s t r) (originalPivotSurfaceScalar K s x)) =
    openSwitchedPivot K r (tripleBand r s t) (originalPivotSurfaceScalar K r x)
  have h := DFunLike.congr_fun (originalSixSurfacePair_snd K (some r) (some s)) x
  change vAtlasTRing K r s (openSwitchedPivot K s (slotBand s r) (originalPivotSurfaceScalar K s x)) =
    openSwitchedPivot K r (slotBand r s) (originalPivotSurfaceScalar K r x) at h
  calc
    _ = rawCycleRing K r s t (replaceSlotOpen K s (slotBand s r) (tripleBand s t r)
          Finset.subset_union_right (openSwitchedPivot K s (slotBand s r) (originalPivotSurfaceScalar K s x))) :=
      congrArg (rawCycleRing K r s t)
        (replaceSlotOpen_read K s (slotBand s r) (tripleBand s t r) Finset.subset_union_right
          (originalPivotSurfaceScalar K s x)).symm
    _ = replaceSlotOpen K r (slotBand r s) (tripleBand r s t) Finset.subset_union_left
          (vAtlasTRing K r s (openSwitchedPivot K s (slotBand s r) (originalPivotSurfaceScalar K s x))) :=
      DFunLike.congr_fun (rawCycle_ring_fac K r s t)
        (openSwitchedPivot K s (slotBand s r) (originalPivotSurfaceScalar K s x))
    _ = openSwitchedPivot K r (tripleBand r s t) (originalPivotSurfaceScalar K r x) :=
      (congrArg (replaceSlotOpen K r (slotBand r s) (tripleBand r s t) Finset.subset_union_left) h).trans
        (replaceSlotOpen_read K r (slotBand r s) (tripleBand r s t) Finset.subset_union_left (originalPivotSurfaceScalar K r x))

theorem originalVVVRotate_over_cat :
    CommRingCat.ofHom (originalVVVSurface K s t r) ≫ CommRingCat.ofHom (rawCycleRing K r s t) =
      CommRingCat.ofHom (originalVVVSurface K r s t) :=
  CommRingCat.hom_ext (originalVVVRotate_over K r s t)

omit [CharZero K] in
theorem originalVVVRotate_old_cocycle :
    CommRingCat.ofHom (rawCycleRing K t r s) ≫ CommRingCat.ofHom (rawCycleRing K s t r) ≫
      CommRingCat.ofHom (rawCycleRing K r s t) = 𝟙 (CommRingCat.of (SwitchedPivot K r (tripleBand r s t))) :=
  CommRingCat.hom_ext (rawCycle_ring_cocycle K r s t)

#print axioms originalVVVRotate_over
#print axioms originalVVVRotate_over_cat
#print axioms originalVVVRotate_old_cocycle
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
