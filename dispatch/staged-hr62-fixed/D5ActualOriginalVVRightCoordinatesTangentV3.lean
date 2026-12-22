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
  simpa only [originalVVLeftSwitchJet, originalVVRelativeSwitchedJet_fst] using actualVV_inverse_jet_snd e

omit [CharZero K] in
theorem originalVVLeftSwitchJet_ell (dp dq : EAt K r) :
    (originalVVLeftSwitchJet K r s dp dq
      (openSwitchedPivot K r (changingSlots r s) (eAtCoeff K r (ell K s)))).snd =
    openSwitchedPivot K r (changingSlots r s) (residualPivotRelativeVelocity K r dp dq) := by
  unfold originalVVLeftSwitchJet
  rw [originalVVRelativeSwitchedJet_read, actualSqZeroScalarMap_snd, residualPivotRelativeJet_C,
    residualCartanRelativeJet_ell, TrivSqZeroExt.snd_mk]

theorem originalVVRightQ_tangent (dp dq : EAt K r) :
    (originalVVLeftSwitchJet K r s dp dq (originalVVRightQOnLeft K r s h)).snd =
      originalVVLeftHOnOverlap K r s *
        openSwitchedPivot K r (changingSlots r s) (residualPivotRelativeVelocity K r dp dq) +
      openSwitchedPivot K r (changingSlots r s) (eAtCoeff K r (ell K s)) *
        (originalVVLeftSwitchJet K r s dp dq (originalVVLeftHOnOverlap K r s)).snd := by
  rw [originalVVRightQOnLeft_read, map_mul, actualJet_snd_mul, originalVVLeftSwitchJet_ell]
  simp only [originalVVLeftSwitchJet, originalVVRelativeSwitchedJet_fst]

#print axioms originalVVRightP_tangent
#print axioms originalVVLeftSwitchJet_ell
#print axioms originalVVRightQ_tangent
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient
end
