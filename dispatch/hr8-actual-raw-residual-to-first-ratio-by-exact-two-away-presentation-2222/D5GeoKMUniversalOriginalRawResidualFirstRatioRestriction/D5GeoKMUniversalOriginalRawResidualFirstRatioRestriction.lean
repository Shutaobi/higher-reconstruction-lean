import D5GeoKMUniversalOriginalRawResidualFirstRatioOpen

/-! The raw same-side residual-to-mixed arrow is the actual first-ratio
localization arrow followed by the verified canonical presentation. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open RawProjectiveMixedSwitch
universe u
variable (K : Type u) [Field K]

def actualRawResidualToFirstRatio (J : Finset (Fin 4)) :
    WholeRawResidualAmbient K J →+* ActualRawMixedFrameAmbient K J :=
  (wholeRawResidualFirstRatioOpenEquiv K J).toRingHom.comp
    (algebraMap (WholeRawResidualAmbient K J) (WholeRawResidualFirstRatioOpen K J))

theorem actualRawResidualToFirstRatio_read (J : Finset (Fin 4)) (a : FirstOriginalReciprocalRawFour K) :
    actualRawResidualToFirstRatio K J (openRead (FirstUProduct K) J a) =
      openRead (FirstRawProjectiveReciprocal K) J (MvPolynomial.map (firstRawProjectiveRead K) a) :=
  wholeRawResidualFirstRatioOpenEquiv_original K J a

theorem actualRawResidualToFirstRatio_C (J : Finset (Fin 4)) (a : FirstUProduct K) :
    actualRawResidualToFirstRatio K J (openRead (FirstUProduct K) J (MvPolynomial.C a)) =
      openRead (FirstRawProjectiveReciprocal K) J (MvPolynomial.C (firstRawProjectiveRead K a)) := by
  rw [actualRawResidualToFirstRatio_read, MvPolynomial.map_C]

theorem actualRawResidualToFirstRatio_coordinate (J : Finset (Fin 4)) (j : Fin 4) :
    actualRawResidualToFirstRatio K J (coordinate (FirstUProduct K) J j) =
      coordinate (FirstRawProjectiveReciprocal K) J j := by
  change actualRawResidualToFirstRatio K J (openRead (FirstUProduct K) J (MvPolynomial.X j)) =
    openRead (FirstRawProjectiveReciprocal K) J (MvPolynomial.X j)
  rw [actualRawResidualToFirstRatio_read, MvPolynomial.map_X]

#print axioms actualRawResidualToFirstRatio_read
#print axioms actualRawResidualToFirstRatio_C
#print axioms actualRawResidualToFirstRatio_coordinate

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
