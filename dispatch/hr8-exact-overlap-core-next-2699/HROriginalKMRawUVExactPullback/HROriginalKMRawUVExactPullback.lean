import HROriginalKMRawMixedPrincipalRange
import HROriginalKMRawMixedPairFlip
import HROriginalKMRawUPreimageV
import HROriginalKMRawUVPrimeMark
import HROriginalKMRawVVExactPullback
import HROriginalKMRawAllNativeGlue

/-! Exact original mixed U/V overlap, and its opposite orientation.
The reverse range simultaneously sees the original first-ratio open
and every changed projective slot; neither is inferred from density. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.HROriginalKMNativePullbackRange
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawUVExactPullback

open W4Universal UniversalResidual HROriginalSecondSixthGlue HROriginalKMRawOriginalCoversSix HROriginalKMRawAllNativeGlue
open HROriginalKMRawUIntoSix HROriginalKMRawULandingPieces HROriginalKMRawVNativeLanding HROriginalKMRawUCoverNativeOpens
open HROriginalKMRawUPreimageV HROriginalKMRawVVReverseRange HROriginalKMRawVVExactPullback HROriginalKMRawUVPrimeMark
open HROriginalKMRawNativeMixedPair HROriginalKMRawMixedPrincipalRange HROriginalKMRawMixedPairFlip
open HROriginalKMRawGraphPrincipalOpens
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance exactMixedPreimageAmbient : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance exactMixedPreimageDense : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))
local instance exactMixedPreimageCut (s : Bool) (f : Fin 4 → Bool) : CommRing (OriginalRawFrameClosureRing K s f) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K s f))

private theorem rawV_lands_in_sixV (g : Fin 4 → Bool) (y : originalRawFrameClosureSpec K true g) :
    (originalRawVIntoSix K g).base y ∈ Set.range (sixOriginalVPart K).base := by
  refine ⟨(originalRawVIntoVAtlas K g).base y, ?_⟩
  change _ = (originalRawVIntoVAtlas K g ≫ sixOriginalVPart K).base y
  rw [Scheme.comp_base_apply]

theorem rawUV_exact_reverse (f g : Fin 4 → Bool)
    (x : originalRawFrameClosureSpec K false f) (y : originalRawFrameClosureSpec K true g)
    (h : (actualRawUIntoSix K f).base x = (originalRawVIntoSix K g).base y) :
    x ∈ Set.range (rawMixedPairLeft K false f (originalVFrameDiff f g)).base := by
  have hx : (actualRawUIntoSix K f).base x ∈ Set.range (sixOriginalVPart K).base := by
    rw [h]
    exact rawV_lands_in_sixV K g y
  have hUV : x ∈ Set.range (actualRawUVIncl K f).base := (rawU_sixVPart_range K f).symm ▸ hx
  obtain ⟨z, hz⟩ := hUV
  have hw : actualRawUVIncl K f ≫ actualRawUIntoSix K f = actualRawUVToV K f ≫ originalRawVIntoSix K f :=
    actualRawUIntoSix_reads K f false
  have hv : (originalRawVIntoSix K f).base ((actualRawUVToV K f).base z) = (originalRawVIntoSix K g).base y := by
    rw [← Scheme.comp_base_apply, ← hw, Scheme.comp_base_apply, hz]
    exact h
  rw [rawMixedPairLeft_exact_range]
  refine ⟨?_, ?_⟩
  · rw [← hz]
    exact (rawUV_prime_residualMark K f (originalVFrameDiff f g) z).mpr
      (rawVV_exact_reverse K f g ((actualRawUVToV K f).base z) y hv)
  · change x ∈ ((PrimeSpectrum.basicOpen (actualRawUVmark K f)) : Set (PrimeSpectrum (OriginalRawFrameClosureRing K false f)))
    rw [← actualRawUVIncl_range]
    exact ⟨z, hz⟩

theorem rawUV_exact_range (f g : Fin 4 → Bool) :
    Set.range (rawMixedPairLeft K false f (originalVFrameDiff f g)).base =
      (actualRawUIntoSix K f).base ⁻¹' Set.range (originalRawVIntoSix K g).base := by
  let J := originalVFrameDiff f g
  let hj := originalFrameDiff_reverse_subset f g
  have hw : rawMixedPairLeft K false f J ≫ actualRawUIntoSix K f =
      rawMixedPairRight K false true f g J hj ≫ originalRawVIntoSix K g :=
    originalRawMixedPairNativeGlue K false true f g J hj
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    use (rawMixedPairRight K false true f g J hj).base y
    simpa only [Scheme.comp_base_apply] using
      congrArg (fun a : RawMixedPairScheme K false f J ⟶ literalSixChartScheme K => a.base y) hw.symm
  · rintro ⟨y, hy⟩
    exact rawUV_exact_reverse K f g x y hy.symm

theorem rawUV_exact_pullback (f g : Fin 4 → Bool) :
    IsPullback (rawMixedPairLeft K false f (originalVFrameDiff f g))
      (rawMixedPairRight K false true f g (originalVFrameDiff f g) (originalFrameDiff_reverse_subset f g))
      (actualRawUIntoSix K f) (originalRawVIntoSix K g) := by
  letI := originalRawVIntoSix_open K g
  letI := rawMixedPairLeft_open K false f (originalVFrameDiff f g)
  exact nativePullback_from_preimage
    (originalRawMixedPairNativeGlue K false true f g _ (originalFrameDiff_reverse_subset f g)) (rawUV_exact_range K f g)

theorem rawVU_exact_pullback (g f : Fin 4 → Bool) :
    IsPullback (rawMixedPairLeft K true g (originalVFrameDiff g f))
      (rawMixedPairRight K true false g f (originalVFrameDiff g f) (originalFrameDiff_reverse_subset g f))
      (originalRawVIntoSix K g) (actualRawUIntoSix K f) := by
  letI := originalRawVIntoSix_open K g
  letI := actualRawUIntoSix_open K f
  have swap_transport (J : Finset (Fin 4)) (hfg : originalVFrameDiff f g ⊆ J)
      (hgf : originalVFrameDiff g f ⊆ J)
      (h : IsPullback (rawMixedPairLeft K false f J) (rawMixedPairRight K false true f g J hgf)
        (actualRawUIntoSix K f) (originalRawVIntoSix K g)) :
      IsPullback (rawMixedPairLeft K true g J) (rawMixedPairRight K true false g f J hfg)
        (originalRawVIntoSix K g) (actualRawUIntoSix K f) := by
    let e := rawMixedPairChange K true false g f J hfg
    let p := h.flip
    have ef : e.hom ≫ rawMixedPairRight K false true f g J hgf = rawMixedPairLeft K true g J :=
      rawMixedPairFlipHom_fst K true false g f J hgf hfg
    have es : e.hom ≫ rawMixedPairLeft K false f J = rawMixedPairRight K true false g f J hfg := rfl
    have hf : (e.trans p.isoPullback).hom ≫ pullback.fst (originalRawVIntoSix K g) (actualRawUIntoSix K f) =
        rawMixedPairLeft K true g J := by
      change (e.hom ≫ p.isoPullback.hom) ≫ _ = _
      rw [Category.assoc, p.isoPullback_hom_fst, ef]
    have hs : (e.trans p.isoPullback).hom ≫ pullback.snd (originalRawVIntoSix K g) (actualRawUIntoSix K f) =
        rawMixedPairRight K true false g f J hfg := by
      change (e.hom ≫ p.isoPullback.hom) ≫ _ = _
      rw [Category.assoc, p.isoPullback_hom_snd, es]
    exact IsPullback.of_iso_pullback ⟨originalRawMixedPairNativeGlue K true false g f J hfg⟩
      (e.trans p.isoPullback) hf hs

  have hand := swap_transport (originalVFrameDiff f g) (fun _ h => h)
    (originalFrameDiff_reverse_subset f g) (rawUV_exact_pullback K f g)
  have hd : originalVFrameDiff f g = originalVFrameDiff g f :=
    le_antisymm (originalFrameDiff_reverse_subset g f) (originalFrameDiff_reverse_subset f g)
  have move : ∀ (J : Finset (Fin 4)) (he : originalVFrameDiff f g = J)
      (hfg : originalVFrameDiff f g ⊆ J),
      IsPullback (rawMixedPairLeft K true g J) (rawMixedPairRight K true false g f J hfg)
        (originalRawVIntoSix K g) (actualRawUIntoSix K f) := by
    intro J he hfg
    subst J
    exact hand
  exact move _ hd (originalFrameDiff_reverse_subset g f)

#print axioms rawUV_exact_reverse
#print axioms rawUV_exact_range
#print axioms rawUV_exact_pullback
#print axioms rawVU_exact_pullback
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawUVExactPullback
