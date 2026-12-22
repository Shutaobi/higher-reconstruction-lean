import HROriginalKMRawAmbientFiveEquiv
import HROriginalKMOriginalRawAmbientOverPolynomial
import D5GeoKMUniversalOriginalRawMixedFrameParityCocycle

/-! The original two kinds of ambient overlap act on the five marked
ratios by reciprocal changes exactly in the switched slots.  On same-side
pairs the first ratio is not made invertible, and on mixed pairs this first
ratio is in the actual coefficient localization, not in a new quotient. -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawAmbientFiveFlip
open HROriginalRawAmbientFiveCoords HROriginalRawAmbientFiveEquiv
open UniversalResidual RawProjectiveMixedSwitch
universe u
variable (K : Type u) [Field K]

local instance markedFlipWhole : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance markedFlipFirst : CommRing (FirstRawProjectiveReciprocal K) :=
  inferInstanceAs (CommRing (Localization.Away (firstFullWireRatio K)))
local instance markedFlipSame (J : Finset (Fin 4)) : CommRing (WholeRawResidualAmbient K J) :=
  inferInstanceAs (CommRing (Local (FirstUProduct K) J))
local instance markedFlipMixed (J : Finset (Fin 4)) : CommRing (ActualRawMixedFrameAmbient K J) :=
  inferInstanceAs (CommRing (Local (FirstRawProjectiveReciprocal K) J))

def frameMarks (a : RawOriginalProjectiveFrame) : Option (Fin 4) → Bool
  | none => a.firstV
  | some j => a.residual j

def ambientMarkedSlot : Option (Fin 4) → FirstOriginalReciprocalRawFour K
  | none => firstRatioInPublishedRaw K
  | some j => MvPolynomial.X j

theorem ambientMarkedSlot_reads (j : Option (Fin 4)) :
    originalRawAmbientMarkedFiveEquiv K (MvPolynomial.X j) = ambientMarkedSlot K j := by
  cases j with
  | none => exact originalRawAmbientMarkedFive_first K
  | some j => exact originalRawAmbientMarkedFive_residual K j

def rawSameSlot (J : Finset (Fin 4)) (j : Option (Fin 4)) : WholeRawResidualAmbient K J :=
  openRead (FirstUProduct K) J (ambientMarkedSlot K j)

def rawMixedSlot (J : Finset (Fin 4)) (j : Option (Fin 4)) : ActualRawMixedFrameAmbient K J :=
  actualRawResidualToFirstRatio K J (rawSameSlot K J j)

theorem rawMixedSlot_first (J : Finset (Fin 4)) :
    rawMixedSlot K J none =
      openRead (FirstRawProjectiveReciprocal K) J (MvPolynomial.C (firstRawProjectiveRead K (firstFullWireRatio K))) :=
  actualRawResidualToFirstRatio_C K J (firstFullWireRatio K)

theorem rawMixedSlot_residual (J : Finset (Fin 4)) (j : Fin 4) :
    rawMixedSlot K J (some j) = coordinate (FirstRawProjectiveReciprocal K) J j :=
  actualRawResidualToFirstRatio_coordinate K J j

theorem rawSameSlot_first_fixed (J L : Finset (Fin 4)) :
    partialSwitch (FirstUProduct K) J L (rawSameSlot K J none) = rawSameSlot K J none :=
  partialSwitch_C (FirstUProduct K) J L (firstFullWireRatio K)

theorem rawSameSlot_residual_fixed (J L : Finset (Fin 4)) (j : Fin 4) (hj : j ∉ L) :
    partialSwitch (FirstUProduct K) J L (rawSameSlot K J (some j)) = rawSameSlot K J (some j) := by
  change partialSwitch (FirstUProduct K) J L (coordinate (FirstUProduct K) J j) = _
  rw [partialSwitch_coordinate, if_neg hj]
  rfl

theorem rawSameSlot_residual_inverse (J L : Finset (Fin 4)) (j : Fin 4) (hj : j ∈ L) (hJ : j ∈ J) :
    rawSameSlot K J (some j) * partialSwitch (FirstUProduct K) J L (rawSameSlot K J (some j)) = 1 := by
  change coordinate (FirstUProduct K) J j * partialSwitch (FirstUProduct K) J L (coordinate (FirstUProduct K) J j) = 1
  rw [partialSwitch_coordinate, if_pos hj]
  exact coordinate_mul_inverse (FirstUProduct K) J j hJ

private theorem rawMixedFirst_fixed_of_same (a b : RawOriginalProjectiveFrame) (J : Finset (Fin 4))
    (h : a.firstV = b.firstV) :
    actualRawProjectiveFrameTransition K a b J (rawMixedSlot K J none) = rawMixedSlot K J none := by
  rw [rawMixedSlot_first]
  unfold actualRawProjectiveFrameTransition mixedRawToggle
  rw [RingHom.comp_apply, partialSwitch_C, show decide (a.firstV ≠ b.firstV) = false from decide_eq_false (not_not_intro h)]
  rfl

theorem rawMixedSlot_first_fixed (a b : RawOriginalProjectiveFrame) (J : Finset (Fin 4))
    (h : frameMarks a none = frameMarks b none) :
    actualRawProjectiveFrameTransition K a b J (rawMixedSlot K J none) = rawMixedSlot K J none :=
  rawMixedFirst_fixed_of_same K a b J h

theorem rawMixedSlot_first_inverse (a b : RawOriginalProjectiveFrame) (J : Finset (Fin 4))
    (h : a.firstV ≠ b.firstV) :
    rawMixedSlot K J none * actualRawProjectiveFrameTransition K a b J (rawMixedSlot K J none) = 1 := by
  let R := FirstRawProjectiveReciprocal K
  let read : R →+* Local R J := (openRead R J).comp MvPolynomial.C
  rw [rawMixedSlot_first]
  unfold actualRawProjectiveFrameTransition mixedRawToggle
  rw [RingHom.comp_apply, partialSwitch_C, show decide (a.firstV ≠ b.firstV) = true from decide_eq_true h]
  change read (firstRawProjectiveRead K (firstFullWireRatio K)) *
    coefficientChange R (firstRawProjectiveFlip K) J (openRead R J (MvPolynomial.C
      (firstRawProjectiveRead K (firstFullWireRatio K)))) = 1
  rw [coefficientChange_C, firstRawProjectiveFlip_ratio]
  change read (firstRawProjectiveRead K (firstFullWireRatio K)) * read (firstRawProjectiveInverse K) = 1
  rw [← map_mul, firstRawProjective_ratio_mul_inverse, map_one]

theorem rawMixedSlot_residual_fixed (a b : RawOriginalProjectiveFrame) (J : Finset (Fin 4)) (j : Fin 4)
    (h : a.residual j = b.residual j) :
    actualRawProjectiveFrameTransition K a b J (rawMixedSlot K J (some j)) = rawMixedSlot K J (some j) := by
  let R := FirstRawProjectiveReciprocal K
  have hj : j ∉ originalVFrameDiff a.residual b.residual :=
    fun hj => (originalVFrameDiff_mem a.residual b.residual j).mp hj h
  rw [rawMixedSlot_residual]
  unfold actualRawProjectiveFrameTransition mixedRawToggle
  rw [RingHom.comp_apply, partialSwitch_coordinate, if_neg hj]
  by_cases he : a.firstV ≠ b.firstV
  · rw [show decide (a.firstV ≠ b.firstV) = true from decide_eq_true he]
    exact coefficientChange_coordinate R (firstRawProjectiveFlip K) J j
  · rw [show decide (a.firstV ≠ b.firstV) = false from decide_eq_false he]
    rfl

theorem rawMixedSlot_residual_inverse (a b : RawOriginalProjectiveFrame) (J : Finset (Fin 4)) (j : Fin 4)
    (h : a.residual j ≠ b.residual j) (hJ : j ∈ J) :
    rawMixedSlot K J (some j) * actualRawProjectiveFrameTransition K a b J (rawMixedSlot K J (some j)) = 1 := by
  let R := FirstRawProjectiveReciprocal K
  have hj := (originalVFrameDiff_mem a.residual b.residual j).mpr h
  rw [rawMixedSlot_residual]
  unfold actualRawProjectiveFrameTransition mixedRawToggle
  rw [RingHom.comp_apply, partialSwitch_coordinate, if_pos hj]
  by_cases he : a.firstV ≠ b.firstV
  · rw [show decide (a.firstV ≠ b.firstV) = true from decide_eq_true he]
    change coordinate R J j * coefficientChange R (firstRawProjectiveFlip K) J (inverseCoordinate R J j) = 1
    rw [coefficientChange_inverseCoordinate R (firstRawProjectiveFlip K) J j hJ]
    exact coordinate_mul_inverse R J j hJ
  · rw [show decide (a.firstV ≠ b.firstV) = false from decide_eq_false he]
    exact coordinate_mul_inverse R J j hJ

#print axioms ambientMarkedSlot_reads
#print axioms rawMixedSlot_first
#print axioms rawMixedSlot_residual
#print axioms rawSameSlot_first_fixed
#print axioms rawSameSlot_residual_fixed
#print axioms rawSameSlot_residual_inverse
#print axioms rawMixedSlot_first_fixed
#print axioms rawMixedSlot_first_inverse
#print axioms rawMixedSlot_residual_fixed
#print axioms rawMixedSlot_residual_inverse

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawAmbientFiveFlip
