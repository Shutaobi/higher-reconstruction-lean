import HROriginalKMRawUIntoSix
import HROriginalKMRawVNativeCommon
import HROriginalKMNativePullbackRange

/-! The exact inverse image of the original sixth affine chart on
every whole raw U frame is its literal D(Pu). The UV check uses the
actual original V--sixth pullback, restricted to the reciprocal leg. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.HROriginalKMNativePullbackRange
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawUPreimageSixth

open HROriginalSecondSixthGlue HROriginalSecondPivotCommon HROriginalFirstRefinement
open HROriginalKMRawUIntoSix HROriginalKMRawULandingPieces HROriginalKMRawVNativeCommon
open HROriginalKMRawUVDenseNative HROriginalKMRawVNativeLanding
open HROriginalKMRawUCoverNativeOpens HROriginalKMRawUCoverNative HROriginalKMRawUTwoOpenOverlap
open HROriginalKMRestrictNativeOverlap
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (f : Fin 4 → Bool)

private theorem rawUPu_to_sixth_reads :
    actualRawUPuIncl K f ≫ actualRawUIntoSix K f =
      actualRawUPuToSixth K f ≫ literalSixChartIncl K none :=
  actualRawUIntoSix_reads K f true

theorem rawUV_to_sixth_pullback :
    IsPullback (actualRawDenseToUV K f) (oldVDenseUToPu K)
      (actualRawUVLanding K f) (literalSixChartIncl K none) := by
  letI := actualRawUVToV_open K f
  let S₆ := Spec (HROriginalKMSixChartSurfaceRingDiagram.originalSixChartRing K none)
  let l : S₆ ⟶ S₆ := 𝟙 S₆
  letI : Mono l := by
    constructor
    intro W α β hw
    simpa only [l, Category.comp_id] using hw
  have hl : oldVDenseUToPu K ≫ l = oldVDenseUToPu K := Category.comp_id _
  have h := exactOverlapRestricted (originalRawVIntoSix_sixth_pair K f)
    (actualRawDenseToUV K f) (oldVDenseUToPu K) (actualRawUVToV K f)
    l (actualRawDenseToUV_toV K f) hl
  simpa only [l, actualRawUVLanding, Category.id_comp] using h

theorem rawU_sixth_range :
    Set.range (actualRawUPuIncl K f).base =
      (actualRawUIntoSix K f).base ⁻¹' Set.range (literalSixChartIncl K none).base := by
  letI := literalSixChartIncl_open K none
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    use (actualRawUPuToSixth K f).base y
    simpa only [Scheme.comp_base_apply] using
      congrArg (fun a : actualRawUPuChart K f ⟶ literalSixChartScheme K => a.base y)
        (rawUPu_to_sixth_reads K f).symm
  · intro hx
    obtain ⟨a, z, hz⟩ := actualRawUCover_jointly K f x
    cases a with
    | false =>
      have h : (actualRawUVIncl K f).base z = x := hz
      have hp : actualRawUVIncl K f ≫ actualRawUIntoSix K f = actualRawUVLanding K f :=
        actualRawUIntoSix_reads K f false
      have hmem : (actualRawUVLanding K f).base z ∈ Set.range (literalSixChartIncl K none).base := by
        rw [← hp, Scheme.comp_base_apply, h]
        exact hx
      have hZ : z ∈ Set.range (actualRawDenseToUV K f).base :=
        (nativePullback_range (rawUV_to_sixth_pullback K f)).symm ▸ hmem
      obtain ⟨y, hy⟩ := hZ
      refine ⟨(actualRawDenseToUPu K f).base y, ?_⟩
      rw [← Scheme.comp_base_apply, actualRawDenseToUPu_incl, ← actualRawDenseToUV_incl, Scheme.comp_base_apply, hy]
      exact h
    | true => exact ⟨z, hz⟩

theorem rawU_sixth_pullback :
    IsPullback (actualRawUPuIncl K f) (actualRawUPuToSixth K f)
      (actualRawUIntoSix K f) (literalSixChartIncl K none) := by
  letI := literalSixChartIncl_open K none
  letI := actualRawUPuIncl_open K f
  exact nativePullback_from_preimage (rawUPu_to_sixth_reads K f) (rawU_sixth_range K f)

#print axioms rawUV_to_sixth_pullback
#print axioms rawU_sixth_range
#print axioms rawU_sixth_pullback

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawUPreimageSixth
