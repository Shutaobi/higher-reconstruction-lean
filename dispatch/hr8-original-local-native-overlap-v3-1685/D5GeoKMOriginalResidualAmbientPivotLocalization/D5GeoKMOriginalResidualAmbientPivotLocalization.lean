import D5GeoKMOriginalResidualGraphTransition
import D5GeoKMUniversalResidualAmbientGeneration

/-! The ambient dehomogenizing overlap localizes the genuine chart
surjection at the image of the same switched-coordinate denominator.
This surjectivity is before native base change; it does not infer
commutation of closure with base change. -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient
universe u
open W4Universal UniversalResidual
variable (K : Type u) [Field K]

def pivotSwitchDenominator (r : Fin 5) (J : Finset (Fin 4)) : EAt K r :=
  ambientResidualRead K r (switchDenominator K J)
abbrev SwitchedPivot (r : Fin 5) (J : Finset (Fin 4)) :=
  Localization.Away (pivotSwitchDenominator K r J)
def openSwitchedPivot (r : Fin 5) (J : Finset (Fin 4)) : EAt K r →+* SwitchedPivot K r J :=
  algebraMap _ _

private theorem switchedPivot_powers_isLocalization (r : Fin 5) (J : Finset (Fin 4)) :
    IsLocalization ((Submonoid.powers (switchDenominator K J)).map (ambientResidualRead K r))
      (SwitchedPivot K r J) := by
  rw [Submonoid.map_powers]
  exact (inferInstance : IsLocalization.Away (pivotSwitchDenominator K r J) (SwitchedPivot K r J))

def localizedAmbientPivotRead (r : Fin 5) (J : Finset (Fin 4)) :
    AmbientOverlap K J →+* SwitchedPivot K r J := by
  letI := switchedPivot_powers_isLocalization K r J
  exact IsLocalization.map (SwitchedPivot K r J) (ambientResidualRead K r)
    ((Submonoid.powers (switchDenominator K J)).le_comap_map)

theorem localizedAmbientPivotRead_on_base (r : Fin 5) (J : Finset (Fin 4)) (a : Ambient K) :
    localizedAmbientPivotRead K r J (ambientOpen K J a) =
      openSwitchedPivot K r J (ambientResidualRead K r a) := by
  letI := switchedPivot_powers_isLocalization K r J
  unfold localizedAmbientPivotRead ambientOpen openSwitchedPivot
  apply IsLocalization.map_eq

variable [CharZero K]

theorem localizedAmbientPivotRead_surj (r : Fin 5) (J : Finset (Fin 4)) :
    Function.Surjective (localizedAmbientPivotRead K r J) := by
  letI := switchedPivot_powers_isLocalization K r J
  exact IsLocalization.map_surjective_of_surjective (Submonoid.powers (switchDenominator K J))
    (AmbientOverlap K J) (SwitchedPivot K r J) (ambientResidual_surjective K r)

#print axioms localizedAmbientPivotRead_on_base
#print axioms localizedAmbientPivotRead_surj

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient
