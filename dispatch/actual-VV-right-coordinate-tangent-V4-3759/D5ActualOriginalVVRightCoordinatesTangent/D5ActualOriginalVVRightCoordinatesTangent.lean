import D5ActualOriginalVVRightCoordinatesOnLeft
import D5ActualOriginalVVSwitchedJetFst

/-! Actual derivatives of the exact right pivot coordinates,
computed in the true left overlap jet. This has no hypothesis
identifying an arbitrary inverse or an arbitrary tangent. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient
open W4Universal UniversalResidual HigherReconstruction.D5ActualAffine
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (r s : Fin 5) (h : r < s)

local instance originalVVLeftTangentPivotRing : CommRing (EAt K r) :=
  Ideal.Quotient.commRing (pivotAtIdeal K r)

local instance originalVVLeftTangentOverlapRing :
    CommRing (SwitchedPivot K r (changingSlots r s)) := by
  change CommRing (Localization.Away (pivotSwitchDenominator K r (changingSlots r s)))
  infer_instance

private def actualVVSquareZeroCommRing (R : Type u) [CommRing R] :
    CommRing (TrivSqZeroExt R R) := inferInstance

local instance originalVVLeftTangentJetRing :
    CommRing (TrivSqZeroExt (SwitchedPivot K r (changingSlots r s))
      (SwitchedPivot K r (changingSlots r s))) :=
  actualVVSquareZeroCommRing (SwitchedPivot K r (changingSlots r s))

def originalVVLeftSwitchJet (dp dq : EAt K r) :=
  originalVVRelativeSwitchedJet K r (changingSlots r s) dp dq

theorem originalVVRightP_tangent (dp dq : EAt K r) :
    (originalVVLeftSwitchJet K r s dp dq (originalVVRightPOnLeft K r s h)).snd =
      -(originalVVRightPOnLeft K r s h ^ 2) *
        (originalVVLeftSwitchJet K r s dp dq (originalVVLeftHOnOverlap K r s)).snd := by
  let j : SwitchedPivot K r (changingSlots r s) →+*
      TrivSqZeroExt (SwitchedPivot K r (changingSlots r s))
        (SwitchedPivot K r (changingSlots r s)) := originalVVLeftSwitchJet K r s dp dq
  have e : j (originalVVLeftHOnOverlap K r s) * j (originalVVRightPOnLeft K r s h) = 1 :=
    (j.map_mul _ _).symm.trans
      ((congrArg j (originalVVLeftH_times_rightP K r s h)).trans (map_one j))
  have hp : (j (originalVVRightPOnLeft K r s h)).fst =
      originalVVRightPOnLeft K r s h :=
    originalVVRelativeSwitchedJet_fst K r (changingSlots r s) dp dq _
  have k := actualVV_inverse_jet_snd e
  rw [hp] at k
  exact k

omit [CharZero K] in
theorem originalVVLeftSwitchJet_ell (dp dq : EAt K r) :
    (originalVVLeftSwitchJet K r s dp dq
      (openSwitchedPivot K r (changingSlots r s) (eAtCoeff K r (ell K s)))).snd =
    openSwitchedPivot K r (changingSlots r s) (residualPivotRelativeVelocity K r dp dq) := by
  let U := residualPivotRelativeJet K r dp dq
  let x := residualPivotV K r
  let y := eAtCoeff K r (MvPolynomial.X (some s))
  have hsum : eAtCoeff K r (ell K s) = x + y := (eAtCoeff K r).map_add _ _
  have readX : (U x).snd = residualPivotRelativeVelocity K r dp dq :=
    congrArg TrivSqZeroExt.snd (residualPivotRelativeJet_V K r dp dq)
  have readY : (U y).snd = 0 :=
    congrArg TrivSqZeroExt.snd (residualPivotRelativeJet_root_fixed K r dp dq s)
  have read : (U (eAtCoeff K r (ell K s))).snd = residualPivotRelativeVelocity K r dp dq := by
    rw [hsum, U.map_add, TrivSqZeroExt.snd_add, readX, readY, add_zero]
  unfold originalVVLeftSwitchJet
  rw [originalVVRelativeSwitchedJet_read, actualSqZeroScalarMap_snd]
  exact congrArg (openSwitchedPivot K r (changingSlots r s)) read

private theorem actualVV_jet_mul_read {R T : Type u} [CommRing R] [CommRing T]
    (j : R →+* TrivSqZeroExt T T) (a b : R) :
    (j (a * b)).snd = (j a).fst * (j b).snd + (j b).fst * (j a).snd :=
  (congrArg TrivSqZeroExt.snd (j.map_mul a b)).trans (actualJet_snd_mul (x := j a) (y := j b))

theorem originalVVRightQ_tangent (dp dq : EAt K r) :
    (originalVVLeftSwitchJet K r s dp dq (originalVVRightQOnLeft K r s h)).snd =
      originalVVLeftHOnOverlap K r s *
        openSwitchedPivot K r (changingSlots r s) (residualPivotRelativeVelocity K r dp dq) +
      openSwitchedPivot K r (changingSlots r s) (eAtCoeff K r (ell K s)) *
        (originalVVLeftSwitchJet K r s dp dq (originalVVLeftHOnOverlap K r s)).snd := by
  let j : SwitchedPivot K r (changingSlots r s) →+*
      TrivSqZeroExt (SwitchedPivot K r (changingSlots r s))
        (SwitchedPivot K r (changingSlots r s)) := originalVVLeftSwitchJet K r s dp dq
  let a := originalVVLeftHOnOverlap K r s
  let b := openSwitchedPivot K r (changingSlots r s) (eAtCoeff K r (ell K s))
  have ha : (j a).fst = a := originalVVRelativeSwitchedJet_fst K r (changingSlots r s) dp dq a
  have hb : (j b).fst = b := originalVVRelativeSwitchedJet_fst K r (changingSlots r s) dp dq b
  have hd : (j b).snd = openSwitchedPivot K r (changingSlots r s)
      (residualPivotRelativeVelocity K r dp dq) := originalVVLeftSwitchJet_ell K r s dp dq
  have hq : originalVVRightQOnLeft K r s h = a * b := originalVVRightQOnLeft_read K r s h
  have hm : (j (a * b)).snd = (j a).fst * (j b).snd + (j b).fst * (j a).snd :=
    actualVV_jet_mul_read j a b
  change (j (originalVVRightQOnLeft K r s h)).snd =
    a * openSwitchedPivot K r (changingSlots r s) (residualPivotRelativeVelocity K r dp dq) +
      b * (j a).snd
  rw [hq, hm, ha, hb, hd]

#print axioms originalVVRightP_tangent
#print axioms originalVVLeftSwitchJet_ell
#print axioms originalVVRightQ_tangent
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient
end
