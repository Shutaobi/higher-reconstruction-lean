import D5ActualKMSpinPlusWallMixedLineRead
import D5GeoKMUniversalSixthActualReciprocalEquiv
import HROriginalKMFirstCommonPuLeg

/-! Send the true mixed original OldVDenseU ring to the actual
spin-plus line overlap. This is obtained by localizing its same
old U sixth read and applying the verified original reciprocal
isomorphism, not by choosing new V coordinates. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalFirstRefinement HROriginalKMPrincipalRingScheme
universe u
variable (K : Type u) [Field K] [CharZero K]

private theorem actualKMSpinPlusWallOriginalUMixed_u_isUnit :
    IsUnit (actualKMSpinPlusWallOriginalUSixthToMixed K (oldUBaseToPu K (oldUV K))) := by
  rw [actualKMSpinPlusWallOriginalUSixthToMixed_base, actualKMSpinPlusWallUSixthBaseRead_u]
  exact actualKMSpinPlusWallUMixed_u_isUnit K

def actualKMSpinPlusWallOriginalUSixthVRead : OldUPrincipalV K →+* ActualKMSpinPlusWallUMixed K :=
  IsLocalization.Away.lift (S := OldUPrincipalV K) (g := actualKMSpinPlusWallOriginalUSixthToMixed K)
    (oldUBaseToPu K (oldUV K)) (actualKMSpinPlusWallOriginalUMixed_u_isUnit K)

theorem actualKMSpinPlusWallOriginalUSixthVRead_sixth (a : OldUPrincipal K) :
    actualKMSpinPlusWallOriginalUSixthVRead K (oldUPrincipalVRead K a) =
      actualKMSpinPlusWallOriginalUSixthToMixed K a :=
  IsLocalization.Away.lift_eq (S := OldUPrincipalV K) (g := actualKMSpinPlusWallOriginalUSixthToMixed K)
    (oldUBaseToPu K (oldUV K)) (actualKMSpinPlusWallOriginalUMixed_u_isUnit K) a

def actualKMSpinPlusWallMixedOldVRead : OldVDenseU K →+* ActualKMSpinPlusWallUMixed K :=
  (actualKMSpinPlusWallOriginalUSixthVRead K).comp (exactReciprocalSixthCommonEquiv K).symm.toRingHom

theorem actualKMSpinPlusWallMixedOldVRead_sixth (a : OldUPrincipal K) :
    actualKMSpinPlusWallMixedOldVRead K (exactSixthVToOldVDenseU K (oldUPrincipalVRead K a)) =
      actualKMSpinPlusWallOriginalUSixthToMixed K a :=
  (congrArg (fun z : OldUPrincipalV K => actualKMSpinPlusWallOriginalUSixthVRead K z)
    ((exactReciprocalSixthCommonEquiv K).symm_apply_apply (oldUPrincipalVRead K a))).trans
      (actualKMSpinPlusWallOriginalUSixthVRead_sixth K a)

theorem actualKMSpinPlusWallMixedOldVRead_old_base (a : OldUBase K) :
    actualKMSpinPlusWallMixedOldVRead K (exactOldUBaseToVDenseU K a) =
      actualKMSpinPlusWallUMixedBase K (actualKMSpinPlusWallUSixthBaseRead K a) :=
  (congrArg (fun z : OldVDenseU K => actualKMSpinPlusWallMixedOldVRead K z)
    (exactReciprocalSixthCommonEquiv_base K a).symm).trans
    ((actualKMSpinPlusWallMixedOldVRead_sixth K (oldUBaseToPu K a)).trans
      (actualKMSpinPlusWallOriginalUSixthToMixed_base K a))

theorem actualKMSpinPlusWallMixedOldVRead_sixth_arrow :
    exactSpecMap (actualKMSpinPlusWallMixedOldVRead K) ≫ oldVDenseUToPu K =
      exactSpecMap (actualKMSpinPlusWallOriginalUSixthToMixed K) := by
  have h : (actualKMSpinPlusWallMixedOldVRead K).comp
      ((exactSixthVToOldVDenseU K).comp (oldUPrincipalVRead K)) = actualKMSpinPlusWallOriginalUSixthToMixed K :=
    RingHom.ext (actualKMSpinPlusWallMixedOldVRead_sixth K)
  simpa only [oldVDenseUToPu, exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp] using
    congrArg (fun f : OldUPrincipal K →+* ActualKMSpinPlusWallUMixed K => Spec.map (CommRingCat.ofHom f)) h

#print axioms actualKMSpinPlusWallOriginalUSixthVRead_sixth
#print axioms actualKMSpinPlusWallMixedOldVRead_sixth
#print axioms actualKMSpinPlusWallMixedOldVRead_old_base
#print axioms actualKMSpinPlusWallMixedOldVRead_sixth_arrow
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
