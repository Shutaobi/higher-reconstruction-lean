import D5GeoKMUniversalOriginalRawWholeFramesFirstRatioTransition

/-! The two candidate sixth marked opens on the actual whole raw u/v
first-projective intersection, before any base change. The original
P_u is transported to U⁻⁵ times the original P_v, also after the
actual affine graph quotient; the multiplying factor is already a unit
from the first projective overlap. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

universe u
variable (K : Type u) [Field K]

local instance originalMarkedRawWholeAmbientRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance originalMarkedRawReciprocalAmbientRing : CommRing (FirstRawReciprocalFourAmbient K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstRawProjectiveReciprocal K)

local instance originalWholesaleFirstRatioRing : CommRing (OriginalRawWholeFirstRatioOpen K) :=
  inferInstanceAs (CommRing (Localization.Away (originalRawWholeFirstRatio K)))

def originalRawWholeRatioPu : OriginalRawWholeFirstRatioOpen K :=
  originalRawWholeFirstRatioRead K (MvPolynomial.C (MvPolynomial.C (oldUPu K)))

def originalRawWholeRatioPv : OriginalRawWholeFirstRatioOpen K :=
  originalRawWholeFirstRatioRead K (MvPolynomial.C (MvPolynomial.C (firstVParamProduct K)))

def originalRawWholeRatioInverse : OriginalRawWholeFirstRatioOpen K :=
  (originalRawWholeFirstRatioPresentation K).symm (MvPolynomial.C (firstRawProjectiveInverse K))

theorem originalRawWholeRatioInverse_isUnit : IsUnit (originalRawWholeRatioInverse K) :=
  IsUnit.map (originalRawWholeFirstRatioPresentation K).symm.toRingHom
    (IsUnit.map MvPolynomial.C (firstRawProjectiveInverse_isUnit K))

private theorem originalRawWholeRatioPu_presentation :
    originalRawWholeFirstRatioPresentation K (originalRawWholeRatioPu K) = firstRawReciprocalFourPu K := by
  rw [originalRawWholeRatioPu, originalRawWholeFirstRatioPresentation_read, MvPolynomial.map_C]
  rfl

private theorem originalRawWholeRatioPv_presentation :
    originalRawWholeFirstRatioPresentation K (originalRawWholeRatioPv K) = firstRawReciprocalFourPv K := by
  rw [originalRawWholeRatioPv, originalRawWholeFirstRatioPresentation_read, MvPolynomial.map_C]
  rfl

theorem originalRawWholeFirstRatioFlip_Pu :
    originalRawWholeFirstRatioFlip K (originalRawWholeRatioPu K) =
      originalRawWholeRatioInverse K ^ 5 * originalRawWholeRatioPv K := by
  let E := originalRawWholeFirstRatioPresentation K
  apply E.injective
  change originalRawWholeFirstRatioPresentation K (originalRawWholeFirstRatioFlip K (originalRawWholeRatioPu K)) =
    originalRawWholeFirstRatioPresentation K (originalRawWholeRatioInverse K ^ 5 * originalRawWholeRatioPv K)
  have h : E (originalRawWholeRatioInverse K) = MvPolynomial.C (firstRawProjectiveInverse K) :=
    E.apply_symm_apply _
  have hp : E (originalRawWholeRatioInverse K ^ 5) =
      MvPolynomial.C (firstRawProjectiveInverse K ^ 5) := by
    calc
      _ = (E (originalRawWholeRatioInverse K)) ^ 5 := map_pow E _ _
      _ = (MvPolynomial.C (firstRawProjectiveInverse K)) ^ 5 := congrArg (fun a => a ^ 5) h
      _ = _ := (map_pow (MvPolynomial.C : FirstRawProjectiveReciprocal K →+* FirstRawReciprocalFourAmbient K) _ _).symm
  rw [originalRawWholeFirstRatioFlip_presentation, originalRawWholeRatioPu_presentation,
    firstRawReciprocalFourEquiv_Pu, map_mul, originalRawWholeRatioPv_presentation, hp]


variable [CharZero K]

local instance originalMarkedRawWholeURing (frame : Fin 4 → Bool) : CommRing (OriginalRawUWholeFirstRatioCut K frame) :=
  Ideal.Quotient.commRing (RingHom.ker (originalRawUWholeFirstRatioDense K frame))
local instance originalMarkedRawWholeVRing (frame : Fin 4 → Bool) : CommRing (OriginalRawVWholeFirstRatioCut K frame) :=
  Ideal.Quotient.commRing (RingHom.ker (originalRawVWholeFirstRatioDense K frame))

def originalRawUWholeFirstRatioCutPu (frame : Fin 4 → Bool) : OriginalRawUWholeFirstRatioCut K frame :=
  Ideal.Quotient.mk (RingHom.ker (originalRawUWholeFirstRatioDense K frame)) (originalRawWholeRatioPu K)

def originalRawVWholeFirstRatioCutPv (frame : Fin 4 → Bool) : OriginalRawVWholeFirstRatioCut K frame :=
  Ideal.Quotient.mk (RingHom.ker (originalRawVWholeFirstRatioDense K frame)) (originalRawWholeRatioPv K)

def originalRawVWholeFirstRatioCutUInv (frame : Fin 4 → Bool) : OriginalRawVWholeFirstRatioCut K frame :=
  Ideal.Quotient.mk (RingHom.ker (originalRawVWholeFirstRatioDense K frame)) (originalRawWholeRatioInverse K)

omit [CharZero K] in
theorem originalRawVWholeFirstRatioCutUInv_isUnit (frame : Fin 4 → Bool) :
    IsUnit (originalRawVWholeFirstRatioCutUInv K frame) :=
  IsUnit.map (Ideal.Quotient.mk (RingHom.ker (originalRawVWholeFirstRatioDense K frame)))
    (originalRawWholeRatioInverse_isUnit K)

theorem originalRawWholeFirstRatioTransition_Pu (frame : Fin 4 → Bool) :
    originalRawWholeFirstRatioTransition K frame (originalRawUWholeFirstRatioCutPu K frame) =
      originalRawVWholeFirstRatioCutUInv K frame ^ 5 * originalRawVWholeFirstRatioCutPv K frame := by
  rw [originalRawUWholeFirstRatioCutPu, originalRawWholeFirstRatioTransition_mk,
    originalRawWholeFirstRatioFlip_Pu, map_mul, map_pow]
  rfl

theorem originalRawWholeFirstRatioTransition_Pu_basicOpen (frame : Fin 4 → Bool) :
    TopologicalSpace.Opens.comap (PrimeSpectrum.comap (originalRawWholeFirstRatioTransition K frame).toRingHom)
        (PrimeSpectrum.basicOpen (originalRawUWholeFirstRatioCutPu K frame)) =
      PrimeSpectrum.basicOpen (originalRawVWholeFirstRatioCutPv K frame) := by
  rw [PrimeSpectrum.comap_basicOpen]
  change PrimeSpectrum.basicOpen
      (originalRawWholeFirstRatioTransition K frame (originalRawUWholeFirstRatioCutPu K frame)) = _
  rw [originalRawWholeFirstRatioTransition_Pu]
  apply TopologicalSpace.Opens.ext
  apply Set.ext
  intro p
  change p ∈ PrimeSpectrum.basicOpen (originalRawVWholeFirstRatioCutUInv K frame ^ 5 *
    originalRawVWholeFirstRatioCutPv K frame) ↔ p ∈ PrimeSpectrum.basicOpen (originalRawVWholeFirstRatioCutPv K frame)
  simp only [PrimeSpectrum.mem_basicOpen, Ideal.unit_mul_mem_iff_mem p.asIdeal
    ((originalRawVWholeFirstRatioCutUInv_isUnit K frame).pow 5)]

#print axioms originalRawWholeFirstRatioFlip_Pu
#print axioms originalRawWholeFirstRatioTransition_Pu
#print axioms originalRawWholeFirstRatioTransition_Pu_basicOpen

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
