import HROriginalKMRawUUPuReverseRange
import HROriginalKMRawUPreimageV
import HROriginalKMRawUVPrimeMark
import HROriginalKMRawVVExactPullback
import HROriginalKMRawAllNativeGlue

/-! Exact U/U intersection in the original native glued target.
The V part uses the real reciprocal raw frames; the Pu part uses
the actual sixth chart. Their authentic two-open cover tests
arbitrary prime points in the whole U-frame. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.HROriginalKMNativePullbackRange
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawUUExactPullback

open UniversalResidual HROriginalSecondSixthGlue HROriginalKMRawOriginalCoversSix HROriginalKMRawAllNativeGlue
open HROriginalKMRawUIntoSix HROriginalKMRawULandingPieces HROriginalKMRawVNativeLanding HROriginalKMRawUCoverNativeOpens
open HROriginalKMRawUCoverNative HROriginalKMRawUPreimageV HROriginalKMRawUVPrimeMark
open HROriginalKMRawUUPuReverseRange HROriginalKMRawVVReverseRange HROriginalKMRawVVExactPullback
open HROriginalKMRawNativeSamePair HROriginalKMRawGraphPrincipalOpens HROriginalKMPrincipalRingScheme
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem rawUV_nativeSix_reads (f : Fin 4 → Bool) :
    actualRawUVIncl K f ≫ actualRawUIntoSix K f = actualRawUVToV K f ≫ originalRawVIntoSix K f :=
  actualRawUIntoSix_reads K f false

theorem rawUU_reverse_on_vPart (f g : Fin 4 → Bool)
    (x : originalRawFrameClosureSpec K false f) (y : originalRawFrameClosureSpec K false g)
    (h : (actualRawUIntoSix K f).base x = (actualRawUIntoSix K g).base y)
    (hx : (actualRawUIntoSix K f).base x ∈ Set.range (sixOriginalVPart K).base) :
    x ∈ PrimeSpectrum.basicOpen (rawSameSideDen K false f (originalVFrameDiff f g)) := by
  have hy : (actualRawUIntoSix K g).base y ∈ Set.range (sixOriginalVPart K).base := h ▸ hx
  have hL : x ∈ Set.range (actualRawUVIncl K f).base := (rawU_sixVPart_range K f).symm ▸ hx
  have hR : y ∈ Set.range (actualRawUVIncl K g).base := (rawU_sixVPart_range K g).symm ▸ hy
  obtain ⟨p, hp⟩ := hL
  obtain ⟨q, hq⟩ := hR
  have hh : (originalRawVIntoSix K f).base ((actualRawUVToV K f).base p) =
      (originalRawVIntoSix K g).base ((actualRawUVToV K g).base q) := by
    rw [← Scheme.comp_base_apply, ← Scheme.comp_base_apply, ← rawUV_nativeSix_reads K f,
      ← rawUV_nativeSix_reads K g, Scheme.comp_base_apply, Scheme.comp_base_apply, hp, hq]
    exact h
  rw [← hp]
  exact (rawUV_prime_residualMark K f (originalVFrameDiff f g) p).mpr
    (rawVV_exact_reverse K f g _ _ hh)

theorem rawUU_exact_reverse (f g : Fin 4 → Bool)
    (x : originalRawFrameClosureSpec K false f) (y : originalRawFrameClosureSpec K false g)
    (h : (actualRawUIntoSix K f).base x = (actualRawUIntoSix K g).base y) :
    x ∈ PrimeSpectrum.basicOpen (rawSameSideDen K false f (originalVFrameDiff f g)) := by
  obtain ⟨a, z, hz⟩ := actualRawUCover_jointly K f x
  cases a with
  | false =>
    have h0 : x ∈ Set.range (actualRawUVIncl K f).base := ⟨z, hz⟩
    have h1 : x ∈ (actualRawUIntoSix K f).base ⁻¹' Set.range (sixOriginalVPart K).base := by
      rw [← rawU_sixVPart_range K f]
      exact h0
    exact rawUU_reverse_on_vPart K f g x y h h1
  | true =>
    have h0 : x ∈ Set.range (actualRawUPuIncl K f).base := ⟨z, hz⟩
    have h1 : x ∈ (actualRawUIntoSix K f).base ⁻¹' Set.range (literalSixChartIncl K none).base := by
      rw [← HROriginalKMRawUPreimageSixth.rawU_sixth_range K f]
      exact h0
    exact rawUU_reverse_on_sixth K f g x y h h1

theorem rawUU_exact_range (f g : Fin 4 → Bool) :
    Set.range (rawSamePairLeft K false f (originalVFrameDiff f g)).base =
      (actualRawUIntoSix K f).base ⁻¹' Set.range (actualRawUIntoSix K g).base := by
  let J := originalVFrameDiff f g
  let hj := originalFrameDiff_reverse_subset f g
  have hw : rawSamePairLeft K false f J ≫ actualRawUIntoSix K f =
      rawSamePairRight K false f g J hj ≫ actualRawUIntoSix K g :=
    originalRawSamePairNativeGlue K false f g J hj
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    use (rawSamePairRight K false f g J hj).base y
    simpa only [Scheme.comp_base_apply] using
      congrArg (fun a : RawSamePairScheme K false f J ⟶ literalSixChartScheme K => a.base y) hw.symm
  · rintro ⟨y, hy⟩
    change x ∈ Set.range (exactSpecMap (rawSameSideFstRing K false f J)).base
    rw [rawSameSideFstRange]
    exact rawUU_exact_reverse K f g x y hy.symm

theorem rawUU_exact_pullback (f g : Fin 4 → Bool) :
    IsPullback (rawSamePairLeft K false f (originalVFrameDiff f g))
      (rawSamePairRight K false f g (originalVFrameDiff f g) (originalFrameDiff_reverse_subset f g))
      (actualRawUIntoSix K f) (actualRawUIntoSix K g) := by
  letI := actualRawUIntoSix_open K g
  letI := rawSamePairLeft_open K false f (originalVFrameDiff f g)
  exact nativePullback_from_preimage
    (originalRawSamePairNativeGlue K false f g _ (originalFrameDiff_reverse_subset f g)) (rawUU_exact_range K f g)

#print axioms rawUV_nativeSix_reads
#print axioms rawUU_reverse_on_vPart
#print axioms rawUU_exact_reverse
#print axioms rawUU_exact_range
#print axioms rawUU_exact_pullback
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawUUExactPullback
