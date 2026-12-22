import D5GeoKMOriginalRawUUPuPairUnit
import D5GeoKMUniversalOriginalRawUUPairSharedCover
import HROriginalKMAwayPresentation
import HROriginalKMTwoAway

/-! The existing *raw* common u/u intersection restricted at its
shared original Pu is the independently constructed double Pu
pair ring. We commute the two actual principal localizations and
read back the first genuine projection, without localizing at V. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open UniversalResidual HROriginalKMRawGraphPrincipalOpens
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance uuSharedPuOriginalAmbientRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance uuSharedPuOriginalRawRing (f : Fin 4 → Bool) : CommRing (OriginalRawFrameClosureRing K false f) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K false f))
local instance uuSharedPuOriginalPairRing (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    CommRing (WholeRawSameSideCut K false f J) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideDense K false f J))

abbrev OriginalRawUUSharedRing (f g : Fin 4 → Bool) :=
  WholeRawSameSideCut K false f (originalVFrameDiff f g)

def originalRawUUSharedPuMark (f g : Fin 4 → Bool) : OriginalRawUUSharedRing K f g :=
  rawSameSideFstRing K false f (originalVFrameDiff f g) (originalWholeRawUSixthPuMark K f)

abbrev OriginalRawUUSharedPuRing (f g : Fin 4 → Bool) := Localization.Away (originalRawUUSharedPuMark K f g)

def originalRawUUSharedPuRead (f g : Fin 4 → Bool) :
    OriginalRawUUSharedRing K f g →+* OriginalRawUUSharedPuRing K f g :=
  algebraMap (OriginalRawUUSharedRing K f g) (OriginalRawUUSharedPuRing K f g)

theorem originalRawUUSharedPuMark_right (f g : Fin 4 → Bool) :
    originalRawUUPairRightRead K f g (originalVFrameDiff f g) (fun _ h => h) (originalWholeRawUSixthPuMark K g) =
      originalRawUUSharedPuMark K f g :=
  originalRawUUPair_reads_same_Pu K f g (originalVFrameDiff f g) (fun _ h => h)

private abbrev rawSharedResMark (f g : Fin 4 → Bool) : OriginalRawFrameClosureRing K false f :=
  rawSameSideDen K false f (originalVFrameDiff f g)

private abbrev rawWholePuMark (f : Fin 4 → Bool) : OriginalRawFrameClosureRing K false f :=
  originalWholeRawUSixthPuMark K f

private theorem rawSharedPrincipal_mk (f g : Fin 4 → Bool) (a : OriginalRawFrameClosureRing K false f) :
    wholeRawSameSideCutPrincipalEquiv K false f (originalVFrameDiff f g)
      (rawSameSideFstRing K false f (originalVFrameDiff f g) a) =
    algebraMap (OriginalRawFrameClosureRing K false f) (Localization.Away (rawSharedResMark K f g)) a :=
  (wholeRawSameSideCutPrincipalEquiv K false f (originalVFrameDiff f g)).apply_symm_apply _

private def rawSharedPuToTwice (f g : Fin 4 → Bool) :
    OriginalRawUUSharedPuRing K f g ≃+* HROriginalKMTwoAway.Twice (rawSharedResMark K f g) (rawWholePuMark K f) :=
  HROriginalKMAwayPresentation.transportAway (wholeRawSameSideCutPrincipalEquiv K false f (originalVFrameDiff f g))
    (originalRawUUSharedPuMark K f g)
    (algebraMap (OriginalRawFrameClosureRing K false f) (Localization.Away (rawSharedResMark K f g)) (rawWholePuMark K f))
    (rawSharedPrincipal_mk K f g (rawWholePuMark K f))

private theorem rawSharedPuToTwice_reads (f g : Fin 4 → Bool) (a : OriginalRawFrameClosureRing K false f) :
    rawSharedPuToTwice K f g (originalRawUUSharedPuRead K f g
      (rawSameSideFstRing K false f (originalVFrameDiff f g) a)) =
    HROriginalKMTwoAway.base (rawSharedResMark K f g) (rawWholePuMark K f) a := by
  let e := wholeRawSameSideCutPrincipalEquiv K false f (originalVFrameDiff f g)
  let z := algebraMap (OriginalRawFrameClosureRing K false f) (Localization.Away (rawSharedResMark K f g)) (rawWholePuMark K f)
  let t := rawSameSideFstRing K false f (originalVFrameDiff f g) a
  let i : Localization.Away (rawSharedResMark K f g) →+*
      HROriginalKMTwoAway.Twice (rawSharedResMark K f g) (rawWholePuMark K f) := algebraMap _ _
  exact (HROriginalKMAwayPresentation.transportAway_read e (originalRawUUSharedPuMark K f g) z
    (rawSharedPrincipal_mk K f g (rawWholePuMark K f)) t).trans
      (congrArg i (rawSharedPrincipal_mk K f g a))

private def rawTwicePuToAlternate (f g : Fin 4 → Bool) :
    HROriginalKMTwoAway.Twice (rawWholePuMark K f) (rawSharedResMark K f g) ≃+*
      Localization.Away (originalRawUUPuPairMark K f g) :=
  HROriginalKMAwayPresentation.transportAway (originalWholeRawUSixthPuEquiv K f)
    (algebraMap (OriginalRawFrameClosureRing K false f) (Localization.Away (rawWholePuMark K f)) (rawSharedResMark K f g))
    (originalRawUUPuPairMark K f g) rfl

def originalRawUUPuAlternatePairRead (f g : Fin 4 → Bool) :
    OriginalRawFrameClosureRing K false f →+* Localization.Away (originalRawUUPuPairMark K f g) :=
  (algebraMap (SixthActualAlternateLocalization K (actualSixthRelativeFrameFlip f))
    (Localization.Away (originalRawUUPuPairMark K f g))).comp (originalWholeRawUSixthPuRead K f)

private theorem rawTwicePuToAlternate_reads (f g : Fin 4 → Bool) (a : OriginalRawFrameClosureRing K false f) :
    rawTwicePuToAlternate K f g (HROriginalKMTwoAway.base (rawWholePuMark K f) (rawSharedResMark K f g) a) =
      originalRawUUPuAlternatePairRead K f g a :=
  HROriginalKMAwayPresentation.transportAway_read (originalWholeRawUSixthPuEquiv K f)
    (algebraMap (OriginalRawFrameClosureRing K false f) (Localization.Away (rawWholePuMark K f)) (rawSharedResMark K f g))
    (originalRawUUPuPairMark K f g) rfl
    (algebraMap (OriginalRawFrameClosureRing K false f) (Localization.Away (rawWholePuMark K f)) a)

def originalRawUUSharedPuEquiv (f g : Fin 4 → Bool) :
    OriginalRawUUSharedPuRing K f g ≃+* Localization.Away (originalRawUUPuPairMark K f g) :=
  (rawSharedPuToTwice K f g).trans ((HROriginalKMTwoAway.swap (rawSharedResMark K f g) (rawWholePuMark K f)).trans
    (rawTwicePuToAlternate K f g))

theorem originalRawUUSharedPuEquiv_left_reads (f g : Fin 4 → Bool) (a : OriginalRawFrameClosureRing K false f) :
    originalRawUUSharedPuEquiv K f g (originalRawUUSharedPuRead K f g
      (rawSameSideFstRing K false f (originalVFrameDiff f g) a)) = originalRawUUPuAlternatePairRead K f g a := by
  change rawTwicePuToAlternate K f g (HROriginalKMTwoAway.swap (rawSharedResMark K f g) (rawWholePuMark K f)
    (rawSharedPuToTwice K f g (originalRawUUSharedPuRead K f g
      (rawSameSideFstRing K false f (originalVFrameDiff f g) a)))) = _
  rw [rawSharedPuToTwice_reads, HROriginalKMTwoAway.swap_read, rawTwicePuToAlternate_reads]

#print axioms originalRawUUSharedPuMark_right
#print axioms originalRawUUSharedPuEquiv
#print axioms originalRawUUSharedPuEquiv_left_reads

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
