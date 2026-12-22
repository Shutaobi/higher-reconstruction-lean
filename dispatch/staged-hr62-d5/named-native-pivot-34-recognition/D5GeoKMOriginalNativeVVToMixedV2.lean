import D5GeoKMOriginalVVToOldMixedArrow
import D5GeoKMOriginalNativeVVOverWire
import D5GeoKMOriginalChangeLeftPushout

/-! Actual V/V restriction to the mixed sixth intersection, by the
already-checked original lower arrow and both true pushouts. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
open CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry
open HROriginalFirstUWireSide HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixArcPairPrincipal
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalCompletedChartPushoutOverWire
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1}) (r s : Fin 5)

open HigherReconstruction.D5Contact.HROriginalChangeLeftPushout

def originalNativeVVToMixed :
    CommRingCat.of (OriginalNativeVV c i r s) ⟶ CommRingCat.of (ActualCompletedVNativeMixed c i) :=
  changeOldPushout (originalNativeVV_isPushout c i r s) (originalMixedNativeCommon_isPushout c i)
    (originalVVToOldMixedArrow K r s) (originalVVToOldMixedArrow_over K r s)

theorem originalNativeVVToMixed_old :
    CommRingCat.ofHom (originalNativeVVOld c i r s) ≫ originalNativeVVToMixed c i r s =
      CommRingCat.ofHom (originalVVToOldMixed K r s) ≫ CommRingCat.ofHom (originalMixedNativeCommonRead c i) :=
  changeOldPushout_old (originalNativeVV_isPushout c i r s) (originalMixedNativeCommon_isPushout c i)
    (originalVVToOldMixedArrow K r s) (originalVVToOldMixedArrow_over K r s)

theorem originalNativeVVToMixed_completed :
    CommRingCat.ofHom (originalNativeVVBase c i r s) ≫ originalNativeVVToMixed c i r s =
      CommRingCat.ofHom (originalMixedNativeCompletedBase c i) :=
  changeOldPushout_base (originalNativeVV_isPushout c i r s) (originalMixedNativeCommon_isPushout c i)
    (originalVVToOldMixedArrow K r s) (originalVVToOldMixedArrow_over K r s)

#print axioms originalNativeVVToMixed_old
#print axioms originalNativeVVToMixed_completed
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
