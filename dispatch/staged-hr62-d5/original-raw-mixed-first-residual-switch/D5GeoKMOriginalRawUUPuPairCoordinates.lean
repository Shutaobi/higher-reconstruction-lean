import D5GeoKMOriginalRawUUPuPairCartan

/-! Original projective coordinates read by the exact two-sided
P_u overlap comparison. Equal frame slots read the same coordinate;
different slots multiply to one. These are all actual raw generators,
not a comparison chosen only on the Cartan subring. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open UniversalResidual W4Universal
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance rawUUPuCoordinateAmbientRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)

def originalRawUUPuPairCoord (f g : Fin 4 → Bool) (j : Fin 4) : OriginalRawUUPuPairRing K f g :=
  algebraMap (SixthActualAlternateLocalization K (actualSixthRelativeFrameFlip f)) (OriginalRawUUPuPairRing K f g)
    (originalWholeRawUSixthPuRead K f (ActualGraphCut.cutRead (firstOriginalUFrameCommon_read K f) (MvPolynomial.X j)))

private theorem originalRawUUPuPairCoord_keep (f g : Fin 4 → Bool) (j : Fin 4)
    (hf : actualSixthRelativeFrameFlip f j ≠ true) :
    originalRawUUPuPairCoord K f g j = originalRawUUPuPairBase K f g (universalSixthGraphRatio K j) := by
  unfold originalRawUUPuPairCoord
  rw [originalWholeRawUSixthPuRead_X, ReciprocalFrame.localizedRead_X_unflipped _ _ _ hf]
  rfl

private theorem originalRawUUPuPairCoord_flip (f g : Fin 4 → Bool) (j : Fin 4)
    (hf : actualSixthRelativeFrameFlip f j = true) :
    originalRawUUPuPairBase K f g (universalSixthGraphRatio K j) * originalRawUUPuPairCoord K f g j = 1 := by
  let A := SixthActualAlternateLocalization K (actualSixthRelativeFrameFlip f)
  let a : A →+* OriginalRawUUPuPairRing K f g := algebraMap A _
  have h := congrArg a (ReciprocalFrame.localizedRead_X_flipped_mul (universalSixthGraphRatio K)
    (actualSixthRelativeFrameFlip f) j hf)
  change a (algebraMap (OldUPrincipal K) A (universalSixthGraphRatio K j) *
    ReciprocalFrame.localizedRead (universalSixthGraphRatio K) (actualSixthRelativeFrameFlip f) (MvPolynomial.X j)) = a 1 at h
  rw [map_mul, map_one] at h
  change a (algebraMap (OldUPrincipal K) A (universalSixthGraphRatio K j)) *
    a (originalWholeRawUSixthPuRead K f (ActualGraphCut.cutRead (firstOriginalUFrameCommon_read K f) (MvPolynomial.X j))) = 1
  rw [originalWholeRawUSixthPuRead_X]
  exact h

theorem originalRawUUPuPairEquiv_sameRatio (f g : Fin 4 → Bool) (j : Fin 4) (h : f j = g j) :
    originalRawUUPuPairEquiv K f g (originalRawUUPuPairCoord K f g j) = originalRawUUPuPairCoord K g f j := by
  have hfg : actualSixthRelativeFrameFlip f j = actualSixthRelativeFrameFlip g j := by
    simp only [actualSixthRelativeFrameFlip, h]
  by_cases hf : actualSixthRelativeFrameFlip f j = true
  · have hg := hfg.symm.trans hf
    apply (isUnit_of_mul_eq_one _ _ (originalRawUUPuPairCoord_flip K g f j hg)).mul_left_cancel
    have hr := congrArg (originalRawUUPuPairEquiv K f g) (originalRawUUPuPairCoord_flip K f g j hf)
    change originalRawUUPuPairEquiv K f g
        (originalRawUUPuPairBase K f g (universalSixthGraphRatio K j) * originalRawUUPuPairCoord K f g j) =
      originalRawUUPuPairEquiv K f g 1 at hr
    rw [map_mul, originalRawUUPuPairEquiv_base, map_one] at hr
    exact hr.trans (originalRawUUPuPairCoord_flip K g f j hg).symm
  · have hg : actualSixthRelativeFrameFlip g j ≠ true := fun hv => hf (hfg.trans hv)
    rw [originalRawUUPuPairCoord_keep K f g j hf, originalRawUUPuPairCoord_keep K g f j hg,
      originalRawUUPuPairEquiv_base]

theorem originalRawUUPuPairEquiv_changedRatio (f g : Fin 4 → Bool) (j : Fin 4) (h : f j ≠ g j) :
    originalRawUUPuPairEquiv K f g (originalRawUUPuPairCoord K f g j) * originalRawUUPuPairCoord K g f j = 1 := by
  have hd : j ∈ ReciprocalFrame.PairAway.changingSlots
      (actualSixthRelativeFrameFlip f) (actualSixthRelativeFrameFlip g) := by
    rw [originalRawUUPu_relative_slots]
    exact (originalVFrameDiff_mem f g j).mpr h
  have hfg := (ReciprocalFrame.PairAway.mem_changingSlots _ _ j).mp hd
  by_cases hf : actualSixthRelativeFrameFlip f j = true
  · have hg : actualSixthRelativeFrameFlip g j ≠ true := fun hv => hfg (hf.trans hv.symm)
    rw [originalRawUUPuPairCoord_keep K g f j hg]
    have hr := congrArg (originalRawUUPuPairEquiv K f g) (originalRawUUPuPairCoord_flip K f g j hf)
    change originalRawUUPuPairEquiv K f g
        (originalRawUUPuPairBase K f g (universalSixthGraphRatio K j) * originalRawUUPuPairCoord K f g j) =
      originalRawUUPuPairEquiv K f g 1 at hr
    rw [map_mul, originalRawUUPuPairEquiv_base, map_one] at hr
    exact (mul_comm _ _).trans hr
  · have hff : actualSixthRelativeFrameFlip f j = false := by
      cases h' : actualSixthRelativeFrameFlip f j
      · rfl
      · exact (hf h').elim
    have hg : actualSixthRelativeFrameFlip g j = true := by
      cases h' : actualSixthRelativeFrameFlip g j
      · exact (hfg (hff.trans h'.symm)).elim
      · rfl
    rw [originalRawUUPuPairCoord_keep K f g j hf, originalRawUUPuPairEquiv_base]
    exact originalRawUUPuPairCoord_flip K g f j hg

#print axioms originalRawUUPuPairEquiv_sameRatio
#print axioms originalRawUUPuPairEquiv_changedRatio

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
