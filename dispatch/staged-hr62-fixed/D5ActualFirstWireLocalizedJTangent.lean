import D5ActualFirstWireRelativeAdjunctionRead

/-! The named tangent on the actual localized raw ring. A pretyped
carrier and explicit CommRing dictionary keep Lean from comparing
the two inferred instances of the nested localization. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u
variable (K : Type u) [Field K]

private def actualFirstRawLocRing : CommRing (FirstWireRawReciprocal K) :=
  inferInstanceAs (CommRing (FirstWireRawReciprocal K))

def actualFirstRawLocTangent : FirstWireRawReciprocal K :=
  @actualFirstWireInverseRatioTangent K ‹Field K›
    (FirstWireRawReciprocal K) (actualFirstRawLocRing K)
    (firstWireRawReciprocalRead K) (firstWireRawRatioInverse K)

def actualFirstRawLocTangentFactor : FirstWireRawReciprocal K :=
  -(firstWireRawRatioInverse K) * firstWireRawRatioInverse K

theorem actualFirstWire_localized_inverse_jacobian :
    actualFirstRawLocTangent K = actualFirstRawLocTangentFactor K := by
  exact @actualFirstWire_inverse_ratio_jacobian K ‹Field K›
    (FirstWireRawReciprocal K) (actualFirstRawLocRing K)
    (firstWireRawReciprocalRead K) (firstWireRawRatioInverse K)

#print axioms actualFirstWire_localized_inverse_jacobian
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
