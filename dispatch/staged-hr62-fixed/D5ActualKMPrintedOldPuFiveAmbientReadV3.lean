import HROriginalKMRawAmbientFiveFlip
import HROriginalKMSecondChartOriginalSurfaceRing
import D5ActualKMPrintedOldPuClearedReads

/-! The Katz--Morrison five printed ratios define one ring map
from the literal original standard affine ambient frame, not five
unrelated scalar values. Its base is the same old Wire quotient and
its five slots use the exact marked ambient polynomial equivalence. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual
open HROriginalRawAmbientFiveCoords HROriginalRawAmbientFiveEquiv HROriginalRawAmbientFiveFlip
open HROriginalKMRawOriginalBaseOverlap HROriginalSecondChartOriginalSurface
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance originalKMPrintedPuFiveAmbientRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)

def originalKMPrintedPuFiveBaseRead : HROriginalWireBase.Raw K →+* OldUPrincipal K :=
  (originalSixthSurfaceScalar K).comp (Ideal.Quotient.mk (HROriginalWireBase.EquationIdeal K))

def originalKMPrintedPuFiveCoordinates : Option (Fin 4) → OldUPrincipal K
  | none => oldUBaseToPu K (oldUV K)
  | some j => originalKMPrintedPuRatio K j

def originalKMPrintedPuMarkedEval : RawMarkedFive K →+* OldUPrincipal K :=
  MvPolynomial.eval₂Hom (originalKMPrintedPuFiveBaseRead K) (originalKMPrintedPuFiveCoordinates K)

def originalKMPrintedPuWholeAmbientRead : FirstOriginalReciprocalRawFour K →+* OldUPrincipal K :=
  (originalKMPrintedPuMarkedEval K).comp (originalRawAmbientMarkedFiveEquiv K).symm.toRingHom

theorem originalKMPrintedPuWholeAmbientRead_base (p : HROriginalWireBase.Raw K) :
    originalKMPrintedPuWholeAmbientRead K (originalRawAmbientBaseRead K p) =
      originalKMPrintedPuFiveBaseRead K p := by
  rw [originalKMPrintedPuWholeAmbientRead, RingHom.comp_apply,
    ← originalRawAmbientMarkedFive_base K p]
  change originalKMPrintedPuMarkedEval K
    ((originalRawAmbientMarkedFiveEquiv K).symm
      ((originalRawAmbientMarkedFiveEquiv K) (MvPolynomial.C p))) =
    originalKMPrintedPuFiveBaseRead K p
  rw [RingEquiv.symm_apply_apply, originalKMPrintedPuMarkedEval, MvPolynomial.eval₂Hom_C]

theorem originalKMPrintedPuWholeAmbientRead_slot (j : Option (Fin 4)) :
    originalKMPrintedPuWholeAmbientRead K (ambientMarkedSlot K j) =
      originalKMPrintedPuFiveCoordinates K j := by
  rw [originalKMPrintedPuWholeAmbientRead, RingHom.comp_apply,
    ← ambientMarkedSlot_reads K j]
  change originalKMPrintedPuMarkedEval K
    ((originalRawAmbientMarkedFiveEquiv K).symm
      ((originalRawAmbientMarkedFiveEquiv K) (MvPolynomial.X j))) =
    originalKMPrintedPuFiveCoordinates K j
  rw [RingEquiv.symm_apply_apply, originalKMPrintedPuMarkedEval, MvPolynomial.eval₂Hom_X']

#print axioms originalKMPrintedPuWholeAmbientRead
#print axioms originalKMPrintedPuWholeAmbientRead_base
#print axioms originalKMPrintedPuWholeAmbientRead_slot

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
