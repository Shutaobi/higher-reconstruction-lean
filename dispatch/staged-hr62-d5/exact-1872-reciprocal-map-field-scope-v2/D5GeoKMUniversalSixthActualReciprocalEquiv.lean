import D5GeoKMUniversalSixthActualReciprocalReadback

/-! The literal isomorphism of the two original universal descriptions of
the same old D(U P_v)=D(V P_u). The maps' composite checks use the two
actual localization universal properties followed by the literal chart
presentations, not a generic quotient replacement. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal
universe u
variable (K : Type u) [Field K]

local instance vChartRecipRing : CommRing (OldVChart K) := Ideal.Quotient.commRing (oldVChartIdeal K)
local instance vChartRecipModule : Module (OldVChart K) (OldVChart K) :=
  @Semiring.toModule (OldVChart K) (Ideal.Quotient.semiring (oldVChartIdeal K))
local instance vChartRecipAction : DistribMulAction (OldVChart K) (OldVChart K) :=
  (vChartRecipModule K).toDistribMulAction

theorem exactReciprocal_oldV_roundtrip :
    (exactSixthVToOldVDenseU K).comp (exactOldVDenseUToSixthV K) = RingHom.id (OldVDenseU K) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (gCoeff K (MvPolynomial.X none)))
  apply IsLocalization.ringHom_ext (Submonoid.powers (oldVProduct K))
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro a
    change exactSixthVToOldVDenseU K (exactOldVDenseUToSixthV K (exactOldVDenseUCartan K a)) =
      exactOldVDenseUCartan K a
    rw [exactOldVDenseUToSixthV_Cartan]
    exact DFunLike.congr_fun (oldCommonCartan_roundtrip K) a
  · intro j
    cases j
    · change exactSixthVToOldVDenseU K (exactOldVDenseUToSixthV K (exactOldVDenseU_X K)) =
        exactOldVDenseU_X K
      rw [exactOldVDenseUToSixthV_X, exactSixthV_oldX_readback]
    · change exactSixthVToOldVDenseU K (exactOldVDenseUToSixthV K (exactOldVDenseU_Y K)) =
        exactOldVDenseU_Y K
      rw [exactOldVDenseUToSixthV_Y, exactSixthV_oldY_readback]

variable [CharZero K]

theorem exactReciprocal_sixth_roundtrip :
    (exactOldVDenseUToSixthV K).comp (exactSixthVToOldVDenseU K) = RingHom.id (OldUPrincipalV K) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (oldUBaseToPu K (oldUV K)))
  apply IsLocalization.ringHom_ext (Submonoid.powers (oldUCoeff K (oldUPu K)))
  apply Ideal.Quotient.ringHom_ext
  apply Polynomial.ringHom_ext
  · intro a
    change exactOldVDenseUToSixthV K (exactSixthVToOldVDenseU K (universalSixthBaseRead K a)) =
      universalSixthBaseRead K a
    rw [exactSixthVToOldVDenseU_base]
    exact DFunLike.congr_fun (newCommonBase_roundtrip K) a
  · change exactOldVDenseUToSixthV K
      (exactSixthVToOldVDenseU K (universalSixthChartRead K (oldUA K))) =
        universalSixthChartRead K (oldUA K)
    exact newCommon_A_roundtrip K

def exactReciprocalSixthCommonEquiv : OldUPrincipalV K ≃+* OldVDenseU K :=
  RingEquiv.ofRingHom (exactSixthVToOldVDenseU K) (exactOldVDenseUToSixthV K)
    (exactReciprocal_oldV_roundtrip K) (exactReciprocal_sixth_roundtrip K)

theorem exactReciprocalSixthCommonEquiv_base (a : OldUBase K) :
    exactReciprocalSixthCommonEquiv K (universalSixthBaseRead K a) = exactOldUBaseToVDenseU K a :=
  exactSixthVToOldVDenseU_base K a

theorem exactReciprocalSixthCommonEquiv_inv_cartan (a : Cartan K) :
    (exactReciprocalSixthCommonEquiv K).symm (exactOldVDenseUCartan K a) =
      universalOldVCartanToSixth K a :=
  exactOldVDenseUToSixthV_Cartan K a

#print axioms exactReciprocal_oldV_roundtrip
#print axioms exactReciprocal_sixth_roundtrip
#print axioms exactReciprocalSixthCommonEquiv
#print axioms exactReciprocalSixthCommonEquiv_base
#print axioms exactReciprocalSixthCommonEquiv_inv_cartan

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
