import HROriginalKMRawNativeMixedPair

/-! The actual raw cross-first overlap is exactly the simultaneous
principal open on the whole source frame: first reciprocal ratio
AND the product of the changed residual ratios. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawMixedPrincipalRange

open W4Universal RawProjectiveMixedSwitch UniversalResidual
open HROriginalKMPrincipalRingScheme HROriginalKMRawGraphPrincipalOpens
open HROriginalKMRawNativeMixedPair HROriginalKMRawNativeSamePair
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance exactMixedRangeAmbient : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance exactMixedRangeResidual (J : Finset (Fin 4)) : CommRing (WholeRawResidualAmbient K J) :=
  inferInstanceAs (CommRing (Local (FirstUProduct K) J))
local instance exactMixedRangeDense : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))
local instance exactMixedRangeWhole (s : Bool) (f : Fin 4 → Bool) : CommRing (originalRawFrameRing K s f) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K s f))
local instance exactMixedRangeOverlap (s : Bool) (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    CommRing (WholeRawSameSideCut K s f J) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideDense K s f J))

def rawWholeFirstMark (s : Bool) (f : Fin 4 → Bool) : originalRawFrameRing K s f :=
  ActualGraphCut.cutRead (wholeRawSameSideBaseDense K s f) (originalRawWholeFirstRatio K)

theorem rawSameSideFst_reads_firstMark (s : Bool) (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    rawSameSideFstRing K s f J (rawWholeFirstMark K s f) = rawMixedFirstRatioDen K s f J :=
  rawSameSideFstRing_mk K s f J (originalRawWholeFirstRatio K)

def rawMixedPairToSame (s : Bool) (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    RawMixedPairScheme K s f J ⟶ RawSamePairScheme K s f J :=
  exactSpecMap (wholeRawSameSideCutFirstRatioRestriction K s f J)

theorem rawMixedPairToSame_reads (s : Bool) (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    rawMixedPairToSame K s f J ≫ rawSamePairLeft K s f J = rawMixedPairLeft K s f J := by
  simp only [rawMixedPairToSame, rawSamePairLeft, rawMixedPairLeft, exactSpecMap, rawWholeToMixedRing,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]

private theorem rawSameSideFst_firstMark_open (s : Bool) (f : Fin 4 → Bool) (J : Finset (Fin 4))
    (x : RawSamePairScheme K s f J) :
    x ∈ PrimeSpectrum.basicOpen (rawMixedFirstRatioDen K s f J) ↔
      (rawSamePairLeft K s f J).base x ∈ PrimeSpectrum.basicOpen (rawWholeFirstMark K s f) := by
  let x₀ : PrimeSpectrum (WholeRawSameSideCut K s f J) := x
  rw [← rawSameSideFst_reads_firstMark]
  change x₀ ∈ PrimeSpectrum.basicOpen (rawSameSideFstRing K s f J (rawWholeFirstMark K s f)) ↔
    PrimeSpectrum.comap (rawSameSideFstRing K s f J) x₀ ∈ PrimeSpectrum.basicOpen (rawWholeFirstMark K s f)
  simp only [PrimeSpectrum.mem_basicOpen, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]

theorem rawMixedPairLeft_exact_range (s : Bool) (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    Set.range (rawMixedPairLeft K s f J).base =
      {x | x ∈ PrimeSpectrum.basicOpen (rawSameSideDen K s f J) ∧
        x ∈ PrimeSpectrum.basicOpen (rawWholeFirstMark K s f)} := by
  let a := rawMixedPairToSame K s f J
  let b := rawSamePairLeft K s f J
  have ha : Set.range a.base = (↑(PrimeSpectrum.basicOpen (rawMixedFirstRatioDen K s f J)) :
      Set (PrimeSpectrum (WholeRawSameSideCut K s f J))) := rawMixedToSameRange K s f J
  have hb : Set.range b.base = (↑(PrimeSpectrum.basicOpen (rawSameSideDen K s f J)) :
      Set (PrimeSpectrum (originalRawFrameRing K s f))) := rawSameSideFstRange K s f J
  have hcomp : a ≫ b = rawMixedPairLeft K s f J := rawMixedPairToSame_reads K s f J
  rw [← hcomp]
  ext x
  change x ∈ Set.range (a ≫ b).base ↔ x ∈ PrimeSpectrum.basicOpen (rawSameSideDen K s f J) ∧
    x ∈ PrimeSpectrum.basicOpen (rawWholeFirstMark K s f)
  constructor
  · rintro ⟨z, hz⟩
    rw [Scheme.comp_base_apply] at hz
    have hx : x ∈ Set.range b.base := ⟨a.base z, hz⟩
    have hy : a.base z ∈ PrimeSpectrum.basicOpen (rawMixedFirstRatioDen K s f J) := by
      change a.base z ∈ ((PrimeSpectrum.basicOpen (rawMixedFirstRatioDen K s f J)) :
        Set (PrimeSpectrum (WholeRawSameSideCut K s f J)))
      rw [← ha]
      exact ⟨z, rfl⟩
    refine ⟨?_, ?_⟩
    · change x ∈ ((PrimeSpectrum.basicOpen (rawSameSideDen K s f J)) : Set (PrimeSpectrum (originalRawFrameRing K s f)))
      rw [← hb]
      exact hx
    · rw [← hz]
      exact (rawSameSideFst_firstMark_open K s f J (a.base z)).mp hy
  · rintro ⟨hx, hx₁⟩
    have hx₂ : x ∈ Set.range b.base := by
      rw [hb]
      exact hx
    obtain ⟨y, hy⟩ := hx₂
    have hy' : y ∈ PrimeSpectrum.basicOpen (rawMixedFirstRatioDen K s f J) :=
      (rawSameSideFst_firstMark_open K s f J y).mpr (hy.symm ▸ hx₁)
    have hy₂ : y ∈ Set.range a.base := by
      rw [ha]
      exact hy'
    obtain ⟨z, hz⟩ := hy₂
    exact ⟨z, by rw [Scheme.comp_base_apply, hz, hy]⟩

#print axioms rawSameSideFst_reads_firstMark
#print axioms rawMixedPairToSame_reads
#print axioms rawMixedPairLeft_exact_range

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawMixedPrincipalRange
