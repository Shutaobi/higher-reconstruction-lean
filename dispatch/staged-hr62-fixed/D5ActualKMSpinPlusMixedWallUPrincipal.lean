import D5ActualKMSpinPlusMixedWallFromU
import D5ActualKMSpinPlusMixedWallCartanPushout
import HROriginalKMSixChartActualPrincipalRings
import HROriginalKMPrincipalPushoutLocalizationInverse

/-! On the U side the genuine U→mixed principal denominator is
the exact old u, not the chart's P_u H denominator. Its specialization
gives the same literal mixed wall as the V₂ leg. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMPrincipalPushoutLocalization HROriginalKMSixChartActualPrincipalRings
open HROriginalKMOriginalCartanBase
universe u
variable (K : Type u) [Field K] [CharZero K]

abbrev actualKMSpinPlusMixedUOldDenom : OldUPrincipal K :=
  originalSixPairFstDen K none (some (2 : Fin 5))

def actualKMSpinPlusMixedWallUDenom : ActualKMSpinPlusWallUAmbientOpen K :=
  actualKMSpinPlusWallUOriginalToAmbient K (actualKMSpinPlusMixedUOldDenom K)

private def actualKMSpinPlusMixedWallUPrincipalData :
    Data (OriginalParameters K) (ActualKMSpinPlusWallBase K) (OldUPrincipal K) (OldVDenseU K)
      (ActualKMSpinPlusWallUAmbientOpen K) (ActualKMSpinPlusMixedWallAmbient K)
      (Localization.Away (actualKMSpinPlusMixedUOldDenom K))
      (Localization.Away (actualKMSpinPlusMixedWallUDenom K)) where
  d := actualKMSpinPlusMixedUOldDenom K
  r := actualKMSpinPlusWallRead K
  rE := actualKMSpinPlusWallUActualCartan K
  rF := actualKMSpinPlusMixedAmbientCartan K
  b := actualKMSpinPlusMixedUOriginalRing K
  tS := actualKMSpinPlusWallUAmbientFromBase K
  tE := actualKMSpinPlusWallUOriginalToAmbient K
  uS := actualKMSpinPlusMixedWallFromBase K
  uF := actualKMSpinPlusMixedWallRead K
  m := actualKMSpinPlusMixedWallFromU K
  tPush := actualKMSpinPlusWallUOriginalAmbient_isPushout K
  uPush := actualKMSpinPlusMixedWallCartan_isPushout K
  bOver := RingHom.ext (actualKMSpinPlusMixedUOriginal_reads_Cartan K)
  mS := RingHom.ext (actualKMSpinPlusMixedWallFromU_reads_base K)
  mE := RingHom.ext (actualKMSpinPlusMixedWallFromU_reads_old K)
  e := originalSixPairFstPrincipalEquiv K none (some (2 : Fin 5))
  read := RingHom.ext (originalSixPairFstPrincipalEquiv_reads K none (some (2 : Fin 5)))
  oldLoc := inferInstance
  newLoc := (inferInstance : IsLocalization.Away (actualKMSpinPlusMixedWallUDenom K)
    (Localization.Away (actualKMSpinPlusMixedWallUDenom K)))

def actualKMSpinPlusMixedWallUPrincipalEquiv :
    Localization.Away (actualKMSpinPlusMixedWallUDenom K) ≃+* ActualKMSpinPlusMixedWallAmbient K :=
  (actualKMSpinPlusMixedWallUPrincipalData K).principalEquiv

theorem actualKMSpinPlusMixedWallUPrincipalEquiv_reads (a : ActualKMSpinPlusWallUAmbientOpen K) :
    actualKMSpinPlusMixedWallUPrincipalEquiv K (algebraMap _ _ a) =
      actualKMSpinPlusMixedWallFromU K a :=
  (actualKMSpinPlusMixedWallUPrincipalData K).principalEquiv_reads a

#print axioms actualKMSpinPlusMixedWallUPrincipalEquiv
#print axioms actualKMSpinPlusMixedWallUPrincipalEquiv_reads
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
