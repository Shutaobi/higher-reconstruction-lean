import D5GeoKMOriginalNativeResidualUnionPushout
import D5GeoKMOriginalNativeVVVOverWire

/-! The actual native V/V/V triple has the true pullback presentation
in rings, before any comparison to Scheme or a completed tensor. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
open CategoryTheory CategoryTheory.Limits
open scoped BigOperators
open HigherReconstruction.D5Contact.Formal.Geometry
open W4Universal UniversalResidual W4NativeSpecialization OriginalRatioAmbient
open HigherReconstruction.D5Contact.HROriginalPrincipalUnionPushout
universe u
variable {K : Type u} [Field K]
variable (c : K) (i : {z : K // z ^ 2 = -1}) (r : Fin 5)

open OriginalRatioAmbient.HROriginalSecondPivotBands
variable [CharZero K]
variable (s t : Fin 5)

omit [CharZero K] in
theorem originalNativeVVV_isPairPushout :
    IsPushout (CommRingCat.ofHom (originalNativeVVFirst c i r s))
      (CommRingCat.ofHom (originalNativeVVFirst c i r t))
      (originalNativeVVVLeft c i r s t) (originalNativeVVVRight c i r s t) :=
  originalNativeResidualUnion_isPushout c i r (slotBand r s) (slotBand r t)

#print axioms originalNativeVVV_isPairPushout
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
