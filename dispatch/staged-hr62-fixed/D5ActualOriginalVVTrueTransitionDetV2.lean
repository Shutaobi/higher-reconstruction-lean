import D5ActualOriginalVVRightCoordinatesTangent
import D5ActualOriginalVVLastSwitchTangentWedge
import Mathlib.Tactic.Ring

/-! Orientation of the actual ordered pivot transition, on the
entire switched overlap. Rows are the true right p_s,q_s read
in the actual left ring; columns are the original p_r,q_r jets.
The determinant is one without restricting further to D(X′). -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient
open W4Universal UniversalResidual HigherReconstruction.D5ActualAffine
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (r s : Fin 5) (h : r < s)

omit [CharZero K] in
private theorem originalVVLeftH_jet_read (dp dq : EAt K r) :
    (originalVVLeftSwitchJet K r s dp dq (originalVVLeftHOnOverlap K r s)).snd =
    openSwitchedPivot K r (changingSlots r s)
      (residualPivotRelativeJet K r dp dq (originalVVLastSwitchLeftValue K r s)).snd := by
  rw [originalVVLeftSwitchJet, originalVVLeftHOnOverlap, originalVVRelativeSwitchedJet_read,
    actualSqZeroScalarMap_snd]

omit [CharZero K] in
theorem originalVVLeftH_wedge_onOverlap :
    (originalVVLeftSwitchJet K r s 1 0 (originalVVLeftHOnOverlap K r s)).snd *
        openSwitchedPivot K r (changingSlots r s) (pAt K r) -
      (originalVVLeftSwitchJet K r s 0 1 (originalVVLeftHOnOverlap K r s)).snd *
        openSwitchedPivot K r (changingSlots r s) (qAt K r) =
      -originalVVLeftHOnOverlap K r s := by
  have h₀ := originalVVLastSwitchLeft_wedge_v K r s
  rw [residualPivotRelativeDQ_V, residualPivotRelativeDP_V] at h₀
  have hs := congrArg (openSwitchedPivot K r (changingSlots r s)) h₀
  rw [originalVVLeftH_jet_read, originalVVLeftH_jet_read]
  simpa only [map_sub, map_mul, map_neg, residualPivotRelativeDP, residualPivotRelativeDQ,
    originalVVLeftHOnOverlap] using hs

def originalVVTrueTransitionDet : SwitchedPivot K r (changingSlots r s) :=
  let j1 := originalVVLeftSwitchJet K r s 1 0
  let j2 := originalVVLeftSwitchJet K r s 0 1
  (j1 (originalVVRightPOnLeft K r s h)).snd * (j2 (originalVVRightQOnLeft K r s h)).snd -
    (j2 (originalVVRightPOnLeft K r s h)).snd * (j1 (originalVVRightQOnLeft K r s h)).snd

theorem originalVVTrueTransitionDet_one : originalVVTrueTransitionDet K r s h = 1 := by
  let H := originalVVLeftHOnOverlap K r s
  let P := originalVVRightPOnLeft K r s h
  let hP := (originalVVLeftSwitchJet K r s 1 0 H).snd
  let hQ := (originalVVLeftSwitchJet K r s 0 1 H).snd
  let vP := openSwitchedPivot K r (changingSlots r s) (qAt K r)
  let vQ := openSwitchedPivot K r (changingSlots r s) (pAt K r)
  let e := openSwitchedPivot K r (changingSlots r s) (eAtCoeff K r (ell K s))
  unfold originalVVTrueTransitionDet
  dsimp only
  rw [originalVVRightP_tangent, originalVVRightP_tangent,
    originalVVRightQ_tangent, originalVVRightQ_tangent]
  simp only [residualPivotRelativeVelocity, mul_one, mul_zero, add_zero, zero_add]
  change (-(P ^ 2) * hP) * (H * vQ + e * hQ) -
    (-(P ^ 2) * hQ) * (H * vP + e * hP) = 1
  have hm : H * P = 1 := originalVVLeftH_times_rightP K r s h
  have hw : hP * vQ - hQ * vP = -H := originalVVLeftH_wedge_onOverlap K r s
  calc
    _ = (-(P ^ 2) * H) * (hP * vQ - hQ * vP) := by ring
    _ = (H * P) ^ 2 := by rw [hw]; ring
    _ = 1 := by rw [hm, one_pow]

#print axioms originalVVLeftH_wedge_onOverlap
#print axioms originalVVTrueTransitionDet_one
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient
end
