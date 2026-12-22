import D5GeoKMUniversalOriginalWholeRawVPivotCover
import HROriginalKMSecondOriginalVFrameAllCover
import HROriginalKMSecondSixthGlue
import HROriginalKMPrincipalRingScheme

/-! The *whole* literal before-wire raw v-frames give the existing
actual normalized native v atlas. No first ratio or pivot denominator
is used to replace any full source frame. -/

open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawVNativeLanding

open HROriginalKMPrincipalRingScheme HROriginalSecondSixthGlue HROriginalSecondToFirst HROriginalSecondPivotCommon
open AlgebraicGeometry.Scheme.HROriginalKMTwoChartGlue
open OriginalRatioAmbient.HROriginalSecondVAtlasGlue OriginalRatioAmbient.HROriginalSecondVAtlasCommonGlued
open OriginalRatioAmbient.HROriginalSecondOriginalVFrameLanding
open OriginalRatioAmbient.HROriginalSecondOriginalVFrameIntoAtlas OriginalRatioAmbient.HROriginalSecondOriginalVFrameOpen
open OriginalRatioAmbient.HROriginalSecondOriginalVFrameAllCover
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (f : Fin 4 → Bool)

def originalRawVNormalizedSpecIso :
    originalRawFrameClosureSpec K true f ≅ originalVFrameScheme K f :=
  exactSpecRingEquiv (originalWholeRawVNormalizedEquiv K f).symm

def originalRawVIntoVAtlas : originalRawFrameClosureSpec K true f ⟶ vOriginalGlued K :=
  (originalRawVNormalizedSpecIso K f).hom ≫ originalVFrameIntoAtlas K f

theorem originalRawVIntoVAtlas_open : IsOpenImmersion (originalRawVIntoVAtlas K f) := by
  unfold originalRawVIntoVAtlas
  letI := originalVFrameIntoAtlas_isOpenImmersion K f
  infer_instance

def originalRawVIntoSix : originalRawFrameClosureSpec K true f ⟶ literalSixChartScheme K :=
  originalRawVIntoVAtlas K f ≫ includeChart (oldCommonToVAtlas K) (oldVDenseUToPu K) false

theorem originalRawVIntoSix_open : IsOpenImmersion (originalRawVIntoSix K f) := by
  unfold originalRawVIntoSix
  letI := originalRawVIntoVAtlas_open K f
  letI := oldCommonToVAtlas_open K
  letI := oldVDenseUToPu_open K
  letI := includeChart_open (oldCommonToVAtlas K) (oldVDenseUToPu K) false
  infer_instance

theorem originalRawVAllFrames_cover (x : vOriginalGlued K) :
    ∃ (f' : Fin 4 → Bool) (y : originalRawFrameClosureSpec K true f'), (originalRawVIntoVAtlas K f').base y = x := by
  obtain ⟨f', y, hy⟩ := originalVAllFrames_cover K x
  let e := originalRawVNormalizedSpecIso K f'
  have h : e.hom.base (e.inv.base y) = y := by
    simp only [← Scheme.comp_base_apply, Iso.inv_hom_id]
    rfl
  refine ⟨f', e.inv.base y, ?_⟩
  change (e.hom ≫ originalVFrameIntoAtlas K f').base (e.inv.base y) = x
  rw [Scheme.comp_base_apply, h, hy]

#print axioms originalRawVIntoVAtlas_open
#print axioms originalRawVIntoSix_open
#print axioms originalRawVAllFrames_cover

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawVNativeLanding
