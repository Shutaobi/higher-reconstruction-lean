import D5ActualOriginalRawUPuStandardAmbientAgreement

/-! Contravariant scheme comparison on the exact standard Pu frame.
The full five-coordinate polynomial equality gives equality of the
two actual affine ambient arrows on the existing Pu entrance. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual
open HROriginalKMPrincipalRingScheme HROriginalKMSixChartSurfaceRingDiagram
open HROriginalKMRawUCoverNativeOpens
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance originalKMPrintedPuSchemeAmbientRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)

def originalKMPrintedPuToStandardAffineAmbient :
    Spec (originalSixChartRing K none) ⟶ Spec (CommRingCat.of (FirstOriginalReciprocalRawFour K)) :=
  exactSpecMap (originalKMPrintedPuWholeAmbientRead K)

theorem actualRawUPuStandard_toPrintedAffineAmbient :
    actualRawUPuIncl K actualSixthStandardFrame ≫ originalRawFrameClosureInclusion K false actualSixthStandardFrame =
      actualRawUPuToSixth K actualSixthStandardFrame ≫ originalKMPrintedPuToStandardAffineAmbient K := by
  change exactSpecMap (originalWholeRawUSixthPuRead K actualSixthStandardFrame) ≫
      exactSpecMap (ActualGraphCut.cutRead (firstOriginalUFrameCommon_read K actualSixthStandardFrame)) =
    exactSpecMap (algebraMap (OldUPrincipal K) (OriginalKMPrintedPuStandardAltRing K)) ≫
      exactSpecMap (originalKMPrintedPuWholeAmbientRead K)
  simp only [exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg
    (fun r : FirstOriginalReciprocalRawFour K →+* OriginalKMPrintedPuStandardAltRing K =>
      Spec.map (CommRingCat.ofHom r))
    (originalRawUPuStandardFrameAmbientRead_printed K)

#print axioms originalKMPrintedPuToStandardAffineAmbient
#print axioms actualRawUPuStandard_toPrintedAffineAmbient

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
