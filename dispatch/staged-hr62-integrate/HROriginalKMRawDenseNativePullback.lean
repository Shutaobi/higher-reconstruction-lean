import HROriginalKMRawAllNativeGlue
import HROriginalKMNativePullbackRange

/-! The fixed original dense open (with its actual OldVDenseU ring)
pulls back to the actual dense principal of every raw frame. No
same-name point, unspecified domain, or changed dense sample. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.HROriginalKMNativePullbackRange
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawDenseNativePullback

open HROriginalSecondSixthGlue HROriginalSecondPivotCommon HROriginalSecondToFirst
open OriginalRatioAmbient.HROriginalSecondVAtlasCommonGlued
open AlgebraicGeometry.Scheme.HROriginalKMTwoChartGlue
open HROriginalKMRawOriginalCoversSix HROriginalKMRawWholeDenseAgreement HROriginalKMRawAllNativeGlue
open HROriginalKMPrincipalRingScheme
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem originalSixDenseLanding_open : IsOpenImmersion (originalSixDenseLanding K) := by
  letI := oldCommonToVAtlas_open K
  letI := oldVDenseUToPu_open K
  letI := includeChart_open (oldCommonToVAtlas K) (oldVDenseUToPu K) false
  unfold originalSixDenseLanding
  infer_instance

theorem originalRawDense_preimage (s : Bool) (f : Fin 4 → Bool) :
    Set.range (originalRawFrameDenseToClosure K s f).base =
      (actualRawFrameIntoSix K s f).base ⁻¹' Set.range (originalSixDenseLanding K).base := by
  let j := actualRawFrameIntoSix K s f
  let a := originalRawFrameDenseToClosure K s f
  let d := originalSixDenseLanding K
  letI : IsOpenImmersion j := actualRawFrameIntoSix_open K s f
  have h : a ≫ j = d := actualRawFrameIntoSix_reads_dense K s f
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    change j.base (a.base y) ∈ Set.range d.base
    exact ⟨y, by rw [← h, Scheme.comp_base_apply]⟩
  · rintro ⟨y, hy⟩
    refine ⟨y, j.isOpenEmbedding.injective ?_⟩
    rw [← Scheme.comp_base_apply, h]
    exact hy

theorem originalRawDense_native_pullback (s : Bool) (f : Fin 4 → Bool) :
    IsPullback (originalRawFrameDenseToClosure K s f) (𝟙 _)
      (actualRawFrameIntoSix K s f) (originalSixDenseLanding K) := by
  letI := originalSixDenseLanding_open K
  letI := originalRawFrameDense_open K s f
  exact nativePullback_from_preimage
    ((actualRawFrameIntoSix_reads_dense K s f).trans (Category.id_comp _).symm)
    (originalRawDense_preimage K s f)

theorem originalSixDense_surface (s : Bool) (f : Fin 4 → Bool) :
    originalSixDenseLanding K ≫ originalSixWireProjection K =
      originalRawFrameDenseToClosure K s f ≫ exactSpecMap (originalWholeRawGraphSurfaceRead K s f) := by
  rw [← actualRawFrameIntoSix_reads_dense K s f, Category.assoc, actualRawFrameIntoSix_native_surface]

#print axioms originalSixDenseLanding_open
#print axioms originalRawDense_preimage
#print axioms originalRawDense_native_pullback
#print axioms originalSixDense_surface
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawDenseNativePullback
