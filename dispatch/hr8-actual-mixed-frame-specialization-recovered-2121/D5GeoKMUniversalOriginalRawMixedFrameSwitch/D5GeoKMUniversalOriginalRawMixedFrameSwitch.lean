import D5GeoKMRawProjectiveMixedLocalizationSwitch
import D5GeoKMUniversalRawFirstProjectiveMarkedFourReciprocal

/-! Mixed first/residual transitions on the actual original raw 2×16
projective atlas before imposing any first wire or graph cut. The first
reciprocal coefficient substitution acts on the unprimed ambient
generators as proved on the whole original first ratio overlap. The
residual substitution acts only on the prescribed marked slots, so the
two orders agree in the *same* product-localized raw ambient. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open RawProjectiveMixedSwitch
universe u
variable (K : Type u) [Field K]

local instance actualRawMixedCoefficientRing : CommRing (FirstRawProjectiveReciprocal K) :=
  inferInstanceAs (CommRing (Localization.Away (firstFullWireRatio K)))

abbrev ActualRawMixedFrameAmbient (J : Finset (Fin 4)) := Local (FirstRawProjectiveReciprocal K) J

abbrev actualRawMixedFirst (J : Finset (Fin 4)) :
    ActualRawMixedFrameAmbient K J →+* ActualRawMixedFrameAmbient K J :=
  coefficientChange (FirstRawProjectiveReciprocal K) (firstRawProjectiveFlip K) J

abbrev actualRawMixedResidual (J L : Finset (Fin 4)) :
    ActualRawMixedFrameAmbient K J →+* ActualRawMixedFrameAmbient K J :=
  partialSwitch (FirstRawProjectiveReciprocal K) J L

theorem actualRawMixedFirstResidual_commute (J L : Finset (Fin 4)) (hL : L ⊆ J) :
    (coefficientChange (FirstRawProjectiveReciprocal K) (firstRawProjectiveFlip K) J).comp
        (partialSwitch (FirstRawProjectiveReciprocal K) J L) =
      (partialSwitch (FirstRawProjectiveReciprocal K) J L).comp
        (coefficientChange (FirstRawProjectiveReciprocal K) (firstRawProjectiveFlip K) J) :=
  coefficientChange_partialSwitch_commute (FirstRawProjectiveReciprocal K) (firstRawProjectiveFlip K) J L hL

theorem actualRawMixedFirst_coordinates (J : Finset (Fin 4)) (j : Fin 4) :
    coefficientChange (FirstRawProjectiveReciprocal K) (firstRawProjectiveFlip K) J
      (coordinate (FirstRawProjectiveReciprocal K) J j) = coordinate (FirstRawProjectiveReciprocal K) J j :=
  coefficientChange_coordinate (FirstRawProjectiveReciprocal K) (firstRawProjectiveFlip K) J j

theorem actualRawMixedResidual_original_coeff (J L : Finset (Fin 4)) (a : FirstRawProjectiveReciprocal K) :
    actualRawMixedResidual K J L (openRead (FirstRawProjectiveReciprocal K) J (MvPolynomial.C a)) =
      openRead (FirstRawProjectiveReciprocal K) J (MvPolynomial.C a) :=
  partialSwitch_C (FirstRawProjectiveReciprocal K) J L a

def actualRawMixedPu (J : Finset (Fin 4)) : ActualRawMixedFrameAmbient K J :=
  openRead (FirstRawProjectiveReciprocal K) J (firstRawReciprocalFourPu K)

def actualRawMixedPv (J : Finset (Fin 4)) : ActualRawMixedFrameAmbient K J :=
  openRead (FirstRawProjectiveReciprocal K) J (firstRawReciprocalFourPv K)

def actualRawMixedInverseFirst (J : Finset (Fin 4)) : ActualRawMixedFrameAmbient K J :=
  openRead (FirstRawProjectiveReciprocal K) J (MvPolynomial.C (firstRawProjectiveInverse K))

theorem actualRawMixedFirst_Pu (J : Finset (Fin 4)) :
    actualRawMixedFirst K J (actualRawMixedPu K J) =
      actualRawMixedInverseFirst K J ^ 5 * actualRawMixedPv K J := by
  let R := FirstRawProjectiveReciprocal K
  let ρ := openRead R J
  change coefficientChange R (firstRawProjectiveFlip K) J
    (ρ (MvPolynomial.C (firstRawProjectiveRead K (MvPolynomial.C (oldUPu K))))) =
      ρ (MvPolynomial.C (firstRawProjectiveInverse K)) ^ 5 *
        ρ (MvPolynomial.C (firstRawProjectiveRead K (MvPolynomial.C (firstVParamProduct K))))
  rw [coefficientChange_C, firstRawProjectiveFlip_Pu, map_mul, map_pow, map_mul, map_pow]

theorem actualRawMixedFirstResidual_Pu (J L : Finset (Fin 4)) :
    (actualRawMixedFirst K J).comp (actualRawMixedResidual K J L) (actualRawMixedPu K J) =
      actualRawMixedInverseFirst K J ^ 5 * actualRawMixedPv K J := by
  change actualRawMixedFirst K J
    (actualRawMixedResidual K J L (openRead (FirstRawProjectiveReciprocal K) J
      (MvPolynomial.C (firstRawProjectiveRead K (MvPolynomial.C (oldUPu K)))))) = _
  rw [actualRawMixedResidual_original_coeff]
  exact actualRawMixedFirst_Pu K J

theorem actualRawMixedInverseFirst_isUnit (J : Finset (Fin 4)) :
    IsUnit (actualRawMixedInverseFirst K J) :=
  IsUnit.map (openRead (FirstRawProjectiveReciprocal K) J)
    (IsUnit.map MvPolynomial.C (firstRawProjectiveInverse_isUnit K))

#print axioms actualRawMixedFirstResidual_commute
#print axioms actualRawMixedFirst_coordinates
#print axioms actualRawMixedFirst_Pu
#print axioms actualRawMixedFirstResidual_Pu
#print axioms actualRawMixedInverseFirst_isUnit

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
