import D5ActualKMPrintedOldPuFiveAmbientRead
import D5ActualOriginalRawUPuPublishedBaseRead
import D5ActualOriginalRawUPuFirstRatio
import D5ActualOriginalRawUPuStandardResidualRead

/-! The entire standard Pu ambient map agrees with the original
raw-frame entrance, on the actual common localization. Extensionality
uses the *same* free polynomial coordinates over the original raw
Wire base, not a choice of independent projective maps. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual HROriginalKMRawOriginalBaseOverlap
open HROriginalRawAmbientFiveCoords HROriginalRawAmbientFiveEquiv HROriginalRawAmbientFiveFlip
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance originalKMPrintedPuFrameAmbientRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)

abbrev OriginalKMPrintedPuStandardAltRing :=
  SixthActualAlternateLocalization K (actualSixthRelativeFrameFlip actualSixthStandardFrame)

def originalRawUPuStandardFrameAmbientRead :
    FirstOriginalReciprocalRawFour K →+* OriginalKMPrintedPuStandardAltRing K :=
  (originalWholeRawUSixthPuRead K actualSixthStandardFrame).comp
    (ActualGraphCut.cutRead (firstOriginalUFrameCommon_read K actualSixthStandardFrame))

theorem originalRawUPuStandardFrameAmbientRead_printed :
    originalRawUPuStandardFrameAmbientRead K =
      (algebraMap (OldUPrincipal K) (OriginalKMPrintedPuStandardAltRing K)).comp
        (originalKMPrintedPuWholeAmbientRead K) := by
  let e := originalRawAmbientMarkedFiveEquiv K
  let S := OriginalKMPrintedPuStandardAltRing K
  let q := ActualGraphCut.cutRead (firstOriginalUFrameCommon_read K actualSixthStandardFrame)
  let A := algebraMap (OldUPrincipal K) S
  have h :
      (originalRawUPuStandardFrameAmbientRead K).comp e.toRingHom =
        (A.comp (originalKMPrintedPuWholeAmbientRead K)).comp e.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro p
      change originalWholeRawUSixthPuRead K actualSixthStandardFrame (q (e (MvPolynomial.C p))) =
        A (originalKMPrintedPuWholeAmbientRead K (e (MvPolynomial.C p)))
      rw [show e (MvPolynomial.C p) = originalRawAmbientBaseRead K p from
          originalRawAmbientMarkedFive_base K p,
        originalWholeRawUSixthPuRead_publishedBase, originalKMPrintedPuWholeAmbientRead_base]
    · intro j
      change originalWholeRawUSixthPuRead K actualSixthStandardFrame (q (e (MvPolynomial.X j))) =
        A (originalKMPrintedPuWholeAmbientRead K (e (MvPolynomial.X j)))
      rw [show e (MvPolynomial.X j) = ambientMarkedSlot K j from ambientMarkedSlot_reads K j,
        originalKMPrintedPuWholeAmbientRead_slot]
      cases j with
      | none => exact originalWholeRawUSixthPuRead_firstRatio K actualSixthStandardFrame
      | some j => exact originalWholeRawUSixthPuRead_standard_residual K j
  apply RingHom.ext
  intro a
  obtain ⟨p, rfl⟩ := e.surjective a
  exact congrArg (fun f : RawMarkedFive K →+* S => f p) h

#print axioms originalRawUPuStandardFrameAmbientRead
#print axioms originalRawUPuStandardFrameAmbientRead_printed

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
