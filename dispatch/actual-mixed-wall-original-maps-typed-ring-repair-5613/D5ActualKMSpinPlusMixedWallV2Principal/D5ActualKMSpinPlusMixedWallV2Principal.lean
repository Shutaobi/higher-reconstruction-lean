import D5ActualKMSpinPlusMixedWallFromV2
import D5ActualKMSpinPlusMixedWallCartanPushout
import HROriginalKMSixChartActualPrincipalRings
import HROriginalKMPrincipalPushoutLocalizationInverse

/-! The actual V₂→mixed original principal overlap remains the
localization at the image of its original denominator over the wall.
This transports the genuine old overlap, not a free replacement. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMPrincipalPushoutLocalization HROriginalKMSixChartActualPrincipalRings
open HROriginalKMOriginalCartanBase UniversalResidual
universe u
variable (K : Type u) [Field K] [CharZero K]

abbrev actualKMSpinPlusMixedV2OldDenom : EAt K 2 :=
  originalSixPairFstDen K (some (2 : Fin 5)) none

def actualKMSpinPlusMixedWallV2Denom : ActualKMSpinPlusWallVPlane K :=
  actualKMSpinPlusWallV2AmbientRead K (actualKMSpinPlusMixedV2OldDenom K)

private def actualKMSpinPlusMixedWallV2PrincipalData :
    Data (OriginalParameters K) (ActualKMSpinPlusWallBase K) (EAt K 2) (OldVDenseU K)
      (ActualKMSpinPlusWallVPlane K) (ActualKMSpinPlusMixedWallAmbient K)
      (Localization.Away (actualKMSpinPlusMixedV2OldDenom K))
      (Localization.Away (actualKMSpinPlusMixedWallV2Denom K)) where
  d := actualKMSpinPlusMixedV2OldDenom K
  r := actualKMSpinPlusWallRead K
  rE := actualKMSpinPlusWallV2ActualCartan K
  rF := actualKMSpinPlusMixedAmbientCartan K
  b := actualKMSpinPlusWallMixedV2OriginalRing K
  tS := MvPolynomial.C
  tE := actualKMSpinPlusWallV2AmbientRead K
  uS := actualKMSpinPlusMixedWallFromBase K
  uF := actualKMSpinPlusMixedWallRead K
  m := actualKMSpinPlusMixedWallFromV2 K
  tPush := actualKMSpinPlusWallV2Ambient_isPushout K
  uPush := actualKMSpinPlusMixedWallCartan_isPushout K
  bOver := RingHom.ext (actualKMSpinPlusMixedV2Original_reads_Cartan K)
  mS := RingHom.ext (actualKMSpinPlusMixedWallFromV2_reads_base K)
  mE := RingHom.ext (actualKMSpinPlusMixedWallFromV2_reads_old K)
  e := originalSixPairFstPrincipalEquiv K (some (2 : Fin 5)) none
  read := RingHom.ext (originalSixPairFstPrincipalEquiv_reads K (some (2 : Fin 5)) none)
  oldLoc := inferInstance
  newLoc := (inferInstance : IsLocalization.Away (actualKMSpinPlusMixedWallV2Denom K)
    (Localization.Away (actualKMSpinPlusMixedWallV2Denom K)))

def actualKMSpinPlusMixedWallV2PrincipalEquiv :
    Localization.Away (actualKMSpinPlusMixedWallV2Denom K) ≃+* ActualKMSpinPlusMixedWallAmbient K :=
  (actualKMSpinPlusMixedWallV2PrincipalData K).principalEquiv

theorem actualKMSpinPlusMixedWallV2PrincipalEquiv_reads (a : ActualKMSpinPlusWallVPlane K) :
    actualKMSpinPlusMixedWallV2PrincipalEquiv K (algebraMap _ _ a) =
      actualKMSpinPlusMixedWallFromV2 K a :=
  (actualKMSpinPlusMixedWallV2PrincipalData K).principalEquiv_reads a

#print axioms actualKMSpinPlusMixedWallV2PrincipalEquiv
#print axioms actualKMSpinPlusMixedWallV2PrincipalEquiv_reads
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
