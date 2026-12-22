import HROriginalKMRawUVNativeResidualMarks

/-! Same original residual principal on the two actual reciprocal
first chart readings, down to prime (rather than geometric) points. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawUVPrimeMark

open W4Universal HROriginalKMPrincipalRingScheme HROriginalKMRawUCoverNativeOpens HROriginalKMRawGraphPrincipalOpens
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance exactUVPrimeBeforeWire : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance exactUVPrimeDense : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))
local instance exactUVPrimeRawCut (s : Bool) (f : Fin 4 → Bool) : CommRing (OriginalRawFrameClosureRing K s f) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K s f))
local instance exactUVPrimeFirstRing : CommRing (OriginalRawWholeFirstRatioOpen K) :=
  inferInstanceAs (CommRing (Localization.Away (originalRawWholeFirstRatio K)))
local instance exactUVPrimeFirstUCut (f : Fin 4 → Bool) : CommRing (OriginalRawUWholeFirstRatioCut K f) :=
  Ideal.Quotient.commRing (RingHom.ker (originalRawUWholeFirstRatioDense K f))
local instance exactUVPrimeFirstVCut (f : Fin 4 → Bool) : CommRing (OriginalRawVWholeFirstRatioCut K f) :=
  Ideal.Quotient.commRing (RingHom.ker (originalRawVWholeFirstRatioDense K f))

theorem actualRawUVToV_reads (f : Fin 4 → Bool) :
    actualRawUVToV K f =
      exactSpecMap ((originalRawWholeFirstRatioTransition K f).symm.toRingHom.comp (actualRawVFirstOpenRead K f)) := by
  change exactSpecMap (originalRawWholeFirstRatioTransition K f).symm.toRingHom ≫
    exactSpecMap (actualRawVFirstOpenRead K f) = _
  simp only [exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

theorem rawUV_prime_residualMark (f : Fin 4 → Bool) (J : Finset (Fin 4)) (x : actualRawUVChart K f) :
    (actualRawUVIncl K f).base x ∈ PrimeSpectrum.basicOpen (rawSameSideDen K false f J) ↔
      (actualRawUVToV K f).base x ∈ PrimeSpectrum.basicOpen (rawSameSideDen K true f J) := by
  let x₀ : PrimeSpectrum (OriginalRawUWholeFirstRatioCut K f) := x
  rw [actualRawUVToV_reads]
  change PrimeSpectrum.comap (actualRawUVRingRead K f) x₀ ∈ PrimeSpectrum.basicOpen (rawSameSideDen K false f J) ↔
    PrimeSpectrum.comap ((originalRawWholeFirstRatioTransition K f).symm.toRingHom.comp (actualRawVFirstOpenRead K f)) x₀ ∈
      PrimeSpectrum.basicOpen (rawSameSideDen K true f J)
  simp only [PrimeSpectrum.mem_basicOpen, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
  change actualRawUVRingRead K f (rawSameSideDen K false f J) ∉ x₀.asIdeal ↔
    (originalRawWholeFirstRatioTransition K f).symm
      (actualRawVFirstOpenRead K f (rawSameSideDen K true f J)) ∉ x₀.asIdeal
  rw [actualRawUVNativeResidualMark_reads_symm]

#print axioms actualRawUVToV_reads
#print axioms rawUV_prime_residualMark
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawUVPrimeMark
