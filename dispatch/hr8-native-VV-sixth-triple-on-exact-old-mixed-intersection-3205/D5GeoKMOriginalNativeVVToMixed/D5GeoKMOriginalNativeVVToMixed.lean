import D5GeoKMOriginalVVToOldMixed
import D5GeoKMOriginalNativeVVOverWire

/-! The genuine V/V pair restriction to the mixed sixth intersection
over the exact completed contraction coefficient map. It is induced
by the old same-ambient restriction and the fixed completion. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
open CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry
open W4Universal UniversalResidual W4NativeSpecialization HROriginalFirstUWireSide HROriginalSecondChartOriginalSurface
open HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixArcPairPrincipal
open OriginalRatioAmbient OriginalRatioAmbient.HROriginalSecondPivotBands OriginalRatioAmbient.HROriginalSecondVAtlasPairs
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalCompletedChartPushoutOverWire
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1}) (r s : Fin 5)

private theorem originalNativeVVToMixed_square :
    CommRingCat.ofHom (originalSixSurfacePair K (some r) (some s)) ≫
        CommRingCat.ofHom ((originalMixedNativeCommonRead c i).comp (originalVVToOldMixed K r s)) =
      CommRingCat.ofHom (wireToActualCompletedTarget c i.1 i.2) ≫
        CommRingCat.ofHom (originalMixedNativeCompletedBase c i) := by
  calc
    _ = CommRingCat.ofHom (originalMixedOldCommonSurfaceArrow (K := K)) ≫
          CommRingCat.ofHom (originalMixedNativeCommonRead c i) :=
      congrArg (fun q => CommRingCat.ofHom ((originalMixedNativeCommonRead c i).comp q))
        (originalVVToOldMixed_over K r s)
    _ = _ := (originalMixedNativeCommon_isPushout c i).w

def originalNativeVVToMixed :
    CommRingCat.of (OriginalNativeVV c i r s) ⟶ CommRingCat.of (ActualCompletedVNativeMixed c i) :=
  (originalNativeVV_isPushout c i r s).desc
    (CommRingCat.ofHom ((originalMixedNativeCommonRead c i).comp (originalVVToOldMixed K r s)))
    (CommRingCat.ofHom (originalMixedNativeCompletedBase c i)) (originalNativeVVToMixed_square c i r s)

theorem originalNativeVVToMixed_old :
    CommRingCat.ofHom (originalNativeVVOld c i r s) ≫ originalNativeVVToMixed c i r s =
      CommRingCat.ofHom (originalVVToOldMixed K r s) ≫ CommRingCat.ofHom (originalMixedNativeCommonRead c i) :=
  (originalNativeVV_isPushout c i r s).inl_desc _ _ (originalNativeVVToMixed_square c i r s)

theorem originalNativeVVToMixed_completed :
    CommRingCat.ofHom (originalNativeVVBase c i r s) ≫ originalNativeVVToMixed c i r s =
      CommRingCat.ofHom (originalMixedNativeCompletedBase c i) :=
  (originalNativeVV_isPushout c i r s).inr_desc _ _ (originalNativeVVToMixed_square c i r s)

#print axioms originalNativeVVToMixed_old
#print axioms originalNativeVVToMixed_completed
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
