import D5GeoKMUniversalFirstFullWireOldUTransport
import D5GeoKMUniversalFirstFullWireOverlapEquiv
import D5GeoKMUniversalFirstActualVCutEquiv

/-!
Place the verified first reciprocal map on the actual normalized
C_u[V⁻¹] and C_v[U⁻¹]. The transports come from the already matched
literal wire ideals. In particular the original A reads U B, and the
corrected old X' and Y' on the v-side are not replaced by unprimed
ambient X̂ or Ŷ. No P_u, P_v, or H is inverted.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal
universe u
variable (K : Type u) [Field K]

abbrev FullFirstOldVReciprocal := Localization.Away (originalOldVU K)

private theorem fullFirstVCut_ratio_map :
    actualFirstVCutEquiv K (fullFirstVRatio K) = originalOldVU K := by
  change firstVProductCutToChart K (firstVProductCutRead K (MvPolynomial.C (oldUV K))) = _
  rw [firstVProductCutToChart_read, firstVRawToOldV_C, firstVBase_read_U]

private theorem fullFirstVCut_localizer_transport :
    (Submonoid.powers (fullFirstVRatio K)).map (actualFirstVCutEquiv K).toMonoidHom =
      Submonoid.powers (originalOldVU K) := by
  rw [Submonoid.map_powers]
  exact congrArg Submonoid.powers (fullFirstVCut_ratio_map K)

private def fullFirstVAwayTransport {R P : Type u} [CommRing R] [CommRing P]
    (e : R ≃+* P) (x : R) (y : P)
    (h : (Submonoid.powers x).map e.toMonoidHom = Submonoid.powers y) :
    Localization.Away x ≃+* Localization.Away y :=
  IsLocalization.ringEquivOfRingEquiv (M := Submonoid.powers x) (T := Submonoid.powers y)
    (Localization.Away x) (Localization.Away y) e h

private theorem fullFirstVAwayTransport_read {R P : Type u} [CommRing R] [CommRing P]
    (e : R ≃+* P) (x : R) (y : P)
    (h : (Submonoid.powers x).map e.toMonoidHom = Submonoid.powers y) (a : R) :
    fullFirstVAwayTransport e x y h (algebraMap R (Localization.Away x) a) =
      algebraMap P (Localization.Away y) (e a) :=
  IsLocalization.ringEquivOfRingEquiv_eq (M := Submonoid.powers x) (T := Submonoid.powers y)
    (S := Localization.Away x) (Q := Localization.Away y) (j := e) h a

def fullFirstVCutLocalizedEquiv : FullFirstVReciprocal K ≃+* FullFirstOldVReciprocal K :=
  fullFirstVAwayTransport (actualFirstVCutEquiv K) (fullFirstVRatio K) (originalOldVU K)
    (fullFirstVCut_localizer_transport K)

theorem fullFirstVCutLocalizedEquiv_read (x : FirstVProductCut K) :
    fullFirstVCutLocalizedEquiv K (fullFirstVRead K x) =
      algebraMap (OldVChart K) (FullFirstOldVReciprocal K) (actualFirstVCutEquiv K x) :=
  fullFirstVAwayTransport_read (actualFirstVCutEquiv K) (fullFirstVRatio K) (originalOldVU K)
    (fullFirstVCut_localizer_transport K) x

theorem fullFirstVCutLocalizedEquiv_U :
    fullFirstVCutLocalizedEquiv K (fullFirstVRawRead K (firstFullWireRatio K)) =
      algebraMap (OldVChart K) (FullFirstOldVReciprocal K) (originalOldVU K) :=
  (fullFirstVCutLocalizedEquiv_read K (fullFirstVRatio K)).trans
    (congrArg (algebraMap (OldVChart K) (FullFirstOldVReciprocal K)) (fullFirstVCut_ratio_map K))

theorem fullFirstVCutLocalizedEquiv_B :
    fullFirstVCutLocalizedEquiv K (fullFirstVRawRead K (firstUProdB K)) =
      algebraMap (OldVChart K) (FullFirstOldVReciprocal K) (originalOldVB K) :=
  (fullFirstVCutLocalizedEquiv_read K (firstVCutB K)).trans
    (congrArg (algebraMap (OldVChart K) (FullFirstOldVReciprocal K)) (actualFirstVCutEquiv_B K))

theorem fullFirstVCutLocalizedEquiv_XPrime :
    fullFirstVCutLocalizedEquiv K (fullFirstVRead K (firstVCutXPrime K)) =
      algebraMap (OldVChart K) (FullFirstOldVReciprocal K) (oldVX K) := by
  have h : actualFirstVCutEquiv K (firstVCutXPrime K) = oldVX K := by
    have g := DFunLike.congr_fun (firstVCutToChart_roundtrip K) (oldVX K)
    change firstVProductCutToChart K (oldVChartToFirstVCut K (oldVX K)) = oldVX K at g
    rw [oldVChartToFirstVCut_X] at g
    exact g
  exact (fullFirstVCutLocalizedEquiv_read K (firstVCutXPrime K)).trans
    (congrArg (algebraMap (OldVChart K) (FullFirstOldVReciprocal K)) h)

theorem fullFirstVCutLocalizedEquiv_YPrime :
    fullFirstVCutLocalizedEquiv K (fullFirstVRead K (firstVCutYPrime K)) =
      algebraMap (OldVChart K) (FullFirstOldVReciprocal K) (oldVY K) := by
  have h : actualFirstVCutEquiv K (firstVCutYPrime K) = oldVY K := by
    have g := DFunLike.congr_fun (firstVCutToChart_roundtrip K) (oldVY K)
    change firstVProductCutToChart K (oldVChartToFirstVCut K (oldVY K)) = oldVY K at g
    rw [oldVChartToFirstVCut_Y] at g
    exact g
  exact (fullFirstVCutLocalizedEquiv_read K (firstVCutYPrime K)).trans
    (congrArg (algebraMap (OldVChart K) (FullFirstOldVReciprocal K)) h)

def actualFirstNormalizedReciprocalEquiv : FullFirstOldUReciprocal K ≃+* FullFirstOldVReciprocal K :=
  ((fullFirstUCutLocalizedEquiv K).symm.trans (actualFirstFullWireOverlapEquiv K)).trans
    (fullFirstVCutLocalizedEquiv K)

private theorem fullFirstNormalized_Aimage :
    actualFirstFullWireOverlapEquiv K (fullFirstURawRead K (firstUProdA K)) =
      fullFirstVRawRead K (firstUProdA K) :=
  (fullFirstUToV_raw K _).trans (firstFullWireFlipRaw_A K _ _)

theorem actualFirstNormalizedReciprocalEquiv_A :
    actualFirstNormalizedReciprocalEquiv K
        (algebraMap (OldUChart K) (FullFirstOldUReciprocal K) (oldUA K)) =
      algebraMap (OldVChart K) (FullFirstOldVReciprocal K) (originalOldVU K) *
        algebraMap (OldVChart K) (FullFirstOldVReciprocal K) (originalOldVB K) := by
  have ha : (fullFirstUCutLocalizedEquiv K).symm
        (algebraMap (OldUChart K) (FullFirstOldUReciprocal K) (oldUA K)) =
      fullFirstURawRead K (firstUProdA K) := by
    apply (fullFirstUCutLocalizedEquiv K).injective
    rw [RingEquiv.apply_symm_apply, fullFirstUCutLocalizedEquiv_A]
  have hv : fullFirstVRawRead K (firstUProdA K) =
      fullFirstVRawRead K (firstFullWireRatio K) * fullFirstVRawRead K (firstUProdB K) := by
    change fullFirstVRead K (firstVProductCutRead K (firstUProdA K)) =
      fullFirstVRead K (firstVCutCoeff K (oldUV K)) * fullFirstVRead K (firstVCutB K)
    rw [firstVCut_A_read, map_mul]
  change fullFirstVCutLocalizedEquiv K
    (actualFirstFullWireOverlapEquiv K ((fullFirstUCutLocalizedEquiv K).symm
      (algebraMap (OldUChart K) (FullFirstOldUReciprocal K) (oldUA K)))) = _
  rw [ha, fullFirstNormalized_Aimage, hv, map_mul, fullFirstVCutLocalizedEquiv_U, fullFirstVCutLocalizedEquiv_B]

#print axioms fullFirstVCutLocalizedEquiv
#print axioms fullFirstVCutLocalizedEquiv_XPrime
#print axioms fullFirstVCutLocalizedEquiv_YPrime
#print axioms actualFirstNormalizedReciprocalEquiv
#print axioms actualFirstNormalizedReciprocalEquiv_A

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
