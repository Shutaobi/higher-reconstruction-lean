import D5ActualFirstWireRelativeAdjunctionCore

/-! Apply the already generic checked adjunction and conormal reads on
the actual unquotiented reciprocal localization. Definitions isolate
the dictionary for the square-zero carrier, not a product ring. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u
variable (K : Type u) [Field K]

abbrev FirstWireRawReciprocal := Localization.Away (firstFullWireRatio K)
def firstWireRawReciprocalRead : FirstUProduct K →+* FirstWireRawReciprocal K := algebraMap _ _
def firstWireRawRatioInverse : FirstWireRawReciprocal K :=
  IsLocalization.Away.invSelf (S := FirstWireRawReciprocal K) (firstFullWireRatio K)

theorem actualFirstWire_localized_ratio_unit :
    firstWireRawReciprocalRead K (firstFullWireRatio K) * firstWireRawRatioInverse K = 1 :=
  IsLocalization.Away.mul_invSelf (S := FirstWireRawReciprocal K) (firstFullWireRatio K)

theorem actualFirstWire_localized_conormal_minus :
    firstFullWireFlipRaw K (firstWireRawReciprocalRead K) (firstWireRawRatioInverse K)
        (firstVProdWireA K) =
      -(firstWireRawRatioInverse K) * firstWireRawReciprocalRead K (firstUProdWireB K) :=
  actualFirstWireFlip_conormal_minus K _ _ (actualFirstWire_localized_ratio_unit K)

theorem actualFirstWire_localized_conormal_plus :
    firstFullWireFlipRaw K (firstWireRawReciprocalRead K) (firstWireRawRatioInverse K)
        (firstVProdWireD K) =
      firstWireRawRatioInverse K * firstWireRawReciprocalRead K (firstUProdWireC K) :=
  actualFirstWireFlip_conormal_plus K _ _ (actualFirstWire_localized_ratio_unit K)

theorem actualFirstWire_localized_inverse_jacobian :
    actualFirstWireInverseRatioTangent K (firstWireRawReciprocalRead K) (firstWireRawRatioInverse K) =
      -(firstWireRawRatioInverse K) * firstWireRawRatioInverse K :=
  actualFirstWire_inverse_ratio_jacobian K (firstWireRawReciprocalRead K) (firstWireRawRatioInverse K)

#print axioms actualFirstWire_localized_ratio_unit
#print axioms actualFirstWire_localized_conormal_minus
#print axioms actualFirstWire_localized_conormal_plus
#print axioms actualFirstWire_localized_inverse_jacobian
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
