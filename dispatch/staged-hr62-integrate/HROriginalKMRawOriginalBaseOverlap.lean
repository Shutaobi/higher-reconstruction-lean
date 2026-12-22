import HROriginalKMRawOriginalBaseFixed
import D5GeoKMUniversalOriginalRawResidualFirstRatioRestriction
import D5GeoKMUniversalOriginalRawMixedFrameParityCocycle

/-! Both actual raw overlap coordinate switches, on the whole
before-wire ambient and on the actual first-common open, preserve
the polynomial contraction base. No raw kernel is used. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawOriginalBaseOverlap

open W4Universal UniversalResidual RawProjectiveMixedSwitch HROriginalWireBase HROriginalKMRawOriginalBaseFixed
universe u
variable (K : Type u) [Field K]

local instance rawBaseOverlapWholeRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance rawBaseOverlapFirstRing : CommRing (FirstRawProjectiveReciprocal K) :=
  inferInstanceAs (CommRing (Localization.Away (firstFullWireRatio K)))
local instance rawBaseOverlapResidualRing (J : Finset (Fin 4)) : CommRing (WholeRawResidualAmbient K J) :=
  inferInstanceAs (CommRing (Local (FirstUProduct K) J))
local instance rawBaseOverlapMixedRing (J : Finset (Fin 4)) : CommRing (ActualRawMixedFrameAmbient K J) :=
  inferInstanceAs (CommRing (Local (FirstRawProjectiveReciprocal K) J))

def originalRawAmbientBaseRead : Raw K →+* FirstOriginalReciprocalRawFour K :=
  MvPolynomial.C.comp (rawInAmbient K)

def originalRawResidualBaseRead (J : Finset (Fin 4)) : Raw K →+* WholeRawResidualAmbient K J :=
  (openRead (FirstUProduct K) J).comp (originalRawAmbientBaseRead K)

def originalRawMixedBaseRead (J : Finset (Fin 4)) : Raw K →+* ActualRawMixedFrameAmbient K J :=
  (actualRawResidualToFirstRatio K J).comp (originalRawResidualBaseRead K J)

theorem originalRawResidualBaseRead_fixed (J L : Finset (Fin 4)) :
    (partialSwitch (FirstUProduct K) J L).comp (originalRawResidualBaseRead K J) =
      originalRawResidualBaseRead K J := by
  apply RingHom.ext
  intro x
  change partialSwitch (FirstUProduct K) J L (openRead (FirstUProduct K) J
    (MvPolynomial.C (rawInAmbient K x))) = _
  exact partialSwitch_C (FirstUProduct K) J L (rawInAmbient K x)

theorem originalRawMixedBaseRead_coefficient (J : Finset (Fin 4)) (x : Raw K) :
    originalRawMixedBaseRead K J x =
      openRead (FirstRawProjectiveReciprocal K) J (MvPolynomial.C (originalRawBaseReciprocalRead K x)) :=
  actualRawResidualToFirstRatio_C K J (rawInAmbient K x)

theorem originalRawMixedBaseRead_fixed (J : Finset (Fin 4)) (a b : RawOriginalProjectiveFrame) :
    (actualRawProjectiveFrameTransition K a b J).comp (originalRawMixedBaseRead K J) =
      originalRawMixedBaseRead K J := by
  apply RingHom.ext
  intro x
  rw [RingHom.comp_apply, originalRawMixedBaseRead_coefficient]
  unfold actualRawProjectiveFrameTransition mixedRawToggle
  rw [RingHom.comp_apply, partialSwitch_C]
  by_cases h : a.firstV ≠ b.firstV
  · rw [show decide (a.firstV ≠ b.firstV) = true from decide_eq_true h]
    change coefficientChange (FirstRawProjectiveReciprocal K) (firstRawProjectiveFlip K) J
      (openRead (FirstRawProjectiveReciprocal K) J (MvPolynomial.C (originalRawBaseReciprocalRead K x))) = _
    rw [coefficientChange_C]
    exact congrArg (fun y => openRead (FirstRawProjectiveReciprocal K) J (MvPolynomial.C y))
      (DFunLike.congr_fun (originalRawBaseReciprocalRead_fixed K) x)
  · rw [show decide (a.firstV ≠ b.firstV) = false from decide_eq_false h]
    rfl

#print axioms originalRawResidualBaseRead_fixed
#print axioms originalRawMixedBaseRead_coefficient
#print axioms originalRawMixedBaseRead_fixed
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawOriginalBaseOverlap
