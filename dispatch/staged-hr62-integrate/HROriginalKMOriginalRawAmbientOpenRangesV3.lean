import HROriginalKMPrincipalRingScheme
import D5GeoKMUniversalOriginalRawResidualFirstRatioRestriction

/-! Native ranges of the actual two kinds of *raw* projective ambient
overlap, before any graph kernel is imposed. A same-first-side pair
does not invert the first coefficient; a cross-first pair also
inverts the original mark C(firstFullWireRatio). -/

open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalRawAmbientOpenRanges

open W4Universal RawProjectiveMixedSwitch HROriginalKMPrincipalRingScheme
universe u
variable (K : Type u) [Field K]

local instance ambientRangeWholeRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance ambientRangeResidualRing (J : Finset (Fin 4)) : CommRing (WholeRawResidualAmbient K J) :=
  inferInstanceAs (CommRing (Localization.Away (denominator (FirstUProduct K) J)))
local instance ambientRangeFirstRing : CommRing (FirstRawProjectiveReciprocal K) :=
  inferInstanceAs (CommRing (Localization.Away (firstFullWireRatio K)))
local instance ambientRangeMixedRing (J : Finset (Fin 4)) : CommRing (ActualRawMixedFrameAmbient K J) :=
  inferInstanceAs (CommRing (Local (FirstRawProjectiveReciprocal K) J))

abbrev rawAmbientAffineSpec : Scheme.{u} := Spec (CommRingCat.of (FirstOriginalReciprocalRawFour K))
abbrev rawAmbientResidualSpec (J : Finset (Fin 4)) : Scheme.{u} := Spec (CommRingCat.of (WholeRawResidualAmbient K J))
abbrev rawAmbientMixedSpec (J : Finset (Fin 4)) : Scheme.{u} := Spec (CommRingCat.of (ActualRawMixedFrameAmbient K J))

def rawAmbientResidualFst (J : Finset (Fin 4)) : rawAmbientResidualSpec K J ⟶ rawAmbientAffineSpec K :=
  exactSpecMap (openRead (FirstUProduct K) J)

def rawAmbientMixedToResidual (J : Finset (Fin 4)) : rawAmbientMixedSpec K J ⟶ rawAmbientResidualSpec K J :=
  exactSpecMap (actualRawResidualToFirstRatio K J)

def rawAmbientMixedFst (J : Finset (Fin 4)) : rawAmbientMixedSpec K J ⟶ rawAmbientAffineSpec K :=
  rawAmbientMixedToResidual K J ≫ rawAmbientResidualFst K J

theorem rawAmbientResidualFst_open (J : Finset (Fin 4)) : IsOpenImmersion (rawAmbientResidualFst K J) :=
  exactSpec_principalOpen _ (denominator (FirstUProduct K) J) (RingEquiv.refl _) rfl

theorem rawAmbientResidualFst_range (J : Finset (Fin 4)) :
    Set.range (rawAmbientResidualFst K J).base =
      ((PrimeSpectrum.basicOpen (denominator (FirstUProduct K) J)) :
        Set (PrimeSpectrum (FirstOriginalReciprocalRawFour K))) :=
  exactSpec_principalRange _ (denominator (FirstUProduct K) J) (RingEquiv.refl _) rfl

theorem rawAmbientMixedToResidual_open (J : Finset (Fin 4)) : IsOpenImmersion (rawAmbientMixedToResidual K J) :=
  exactSpec_principalOpen _ (wholeRawResidualFirstRatioDen K J) (wholeRawResidualFirstRatioOpenEquiv K J)
    rfl

theorem rawAmbientMixedToResidual_range (J : Finset (Fin 4)) :
    Set.range (rawAmbientMixedToResidual K J).base =
      ((PrimeSpectrum.basicOpen (wholeRawResidualFirstRatioDen K J)) :
        Set (PrimeSpectrum (WholeRawResidualAmbient K J))) :=
  exactSpec_principalRange _ (wholeRawResidualFirstRatioDen K J) (wholeRawResidualFirstRatioOpenEquiv K J)
    rfl

theorem rawAmbientMixedFst_open (J : Finset (Fin 4)) : IsOpenImmersion (rawAmbientMixedFst K J) := by
  unfold rawAmbientMixedFst
  letI := rawAmbientMixedToResidual_open K J
  letI := rawAmbientResidualFst_open K J
  infer_instance

private theorem firstMark_comap (J : Finset (Fin 4)) (x : rawAmbientResidualSpec K J) :
    x ∈ PrimeSpectrum.basicOpen (wholeRawResidualFirstRatioDen K J) ↔
      (rawAmbientResidualFst K J).base x ∈ PrimeSpectrum.basicOpen (originalRawWholeFirstRatio K) := by
  change (openRead (FirstUProduct K) J (originalRawWholeFirstRatio K)) ∉
      (x : PrimeSpectrum (WholeRawResidualAmbient K J)).asIdeal ↔
      originalRawWholeFirstRatio K ∉ (PrimeSpectrum.comap (openRead (FirstUProduct K) J) x).asIdeal
  rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]

theorem rawAmbientMixedFst_range (J : Finset (Fin 4)) :
    Set.range (rawAmbientMixedFst K J).base =
      {x : PrimeSpectrum (FirstOriginalReciprocalRawFour K) |
        x ∈ PrimeSpectrum.basicOpen (denominator (FirstUProduct K) J) ∧
        x ∈ PrimeSpectrum.basicOpen (originalRawWholeFirstRatio K)} := by
  let a := rawAmbientMixedToResidual K J
  let b := rawAmbientResidualFst K J
  have ha := rawAmbientMixedToResidual_range K J
  have hb := rawAmbientResidualFst_range K J
  ext x
  change x ∈ Set.range (a ≫ b).base ↔
    x ∈ PrimeSpectrum.basicOpen (denominator (FirstUProduct K) J) ∧
    x ∈ PrimeSpectrum.basicOpen (originalRawWholeFirstRatio K)
  constructor
  · rintro ⟨z, hz⟩
    rw [Scheme.comp_base_apply] at hz
    have hx : x ∈ Set.range b.base := ⟨a.base z, hz⟩
    have hy : a.base z ∈ PrimeSpectrum.basicOpen (wholeRawResidualFirstRatioDen K J) := by
      change a.base z ∈ ((PrimeSpectrum.basicOpen (wholeRawResidualFirstRatioDen K J)) :
        Set (PrimeSpectrum (WholeRawResidualAmbient K J)))
      rw [← ha]
      exact ⟨z, rfl⟩
    have hmark : x ∈ PrimeSpectrum.basicOpen (denominator (FirstUProduct K) J) := by
      change x ∈ ((PrimeSpectrum.basicOpen (denominator (FirstUProduct K) J)) :
        Set (PrimeSpectrum (FirstOriginalReciprocalRawFour K)))
      rw [← hb]
      exact hx
    refine ⟨hmark, ?_⟩
    rw [← hz]
    exact (firstMark_comap K J (a.base z)).mp hy
  · rintro ⟨hx, hx₁⟩
    have hx₂ : x ∈ Set.range b.base := hb.symm ▸ hx
    obtain ⟨y, hy⟩ := hx₂
    have hy' : y ∈ PrimeSpectrum.basicOpen (wholeRawResidualFirstRatioDen K J) :=
      (firstMark_comap K J y).mpr (hy.symm ▸ hx₁)
    have hy₂ : y ∈ Set.range a.base := ha.symm ▸ hy'
    obtain ⟨z, hz⟩ := hy₂
    exact ⟨z, by rw [Scheme.comp_base_apply, hz, hy]⟩

#print axioms rawAmbientResidualFst_open
#print axioms rawAmbientResidualFst_range
#print axioms rawAmbientMixedToResidual_open
#print axioms rawAmbientMixedToResidual_range
#print axioms rawAmbientMixedFst_open
#print axioms rawAmbientMixedFst_range

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalRawAmbientOpenRanges
