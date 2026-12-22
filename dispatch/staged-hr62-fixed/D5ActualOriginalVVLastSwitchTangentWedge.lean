import D5ActualOriginalVVLastSwitchCoordinates
import D5ActualOriginalResidualCanonicalJacobian
import Mathlib.Tactic.Ring

/-! Relative derivative of the actual last switch h=q_r*middle(v)
in the original left pivot. Its determinant with v is -h on the
literal unlocalized chart, without convenience assumptions on
the intermediate root factors. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient
open W4Universal UniversalResidual HigherReconstruction.D5ActualAffine
universe u
variable (K : Type u) [Field K]
variable (r s : Fin 5)

local instance originalVVMiddlePivotRing : CommRing (EAt K r) :=
  Ideal.Quotient.commRing (pivotAtIdeal K r)

private theorem originalVVMiddleRelativeJet_fst (w : EAt K r) (a : Cartan K) :
    (residualCartanRelativeJet K r w a).fst = eAtCoeff K r a :=
  actualMvJet_fst _ _ _

def originalVVLastSwitchMiddle : Cartan K :=
  rightInterval K r (originalVVLastSwitchSlot s).castSucc

theorem originalVVLastSwitchLeft_tangent (dp dq : EAt K r) :
    (residualPivotRelativeJet K r dp dq (originalVVLastSwitchLeftValue K r s)).snd =
      qAt K r * (residualPivotRelativeVelocity K r dp dq *
        (residualCartanRelativeJet K r 1 (originalVVLastSwitchMiddle K r s)).snd) +
      eAtCoeff K r (originalVVLastSwitchMiddle K r s) * dq := by
  change (residualPivotRelativeJet K r dp dq
    (qAt K r * eAtCoeff K r (originalVVLastSwitchMiddle K r s))).snd = _
  rw [map_mul, actualJet_snd_mul, residualPivotRelativeJet_Q, residualPivotRelativeJet_C,
    originalVVMiddleRelativeJet_fst, residualCartanRelativeJet_snd]
  simp only [TrivSqZeroExt.fst_mk, TrivSqZeroExt.snd_mk]

theorem originalVVLastSwitchLeft_wedge_v :
    residualPivotRelativeDP K r (originalVVLastSwitchLeftValue K r s) *
        residualPivotRelativeDQ K r (residualPivotV K r) -
      residualPivotRelativeDQ K r (originalVVLastSwitchLeftValue K r s) *
        residualPivotRelativeDP K r (residualPivotV K r) =
      -originalVVLastSwitchLeftValue K r s := by
  rw [residualPivotRelativeDQ_V, residualPivotRelativeDP_V]
  unfold residualPivotRelativeDP residualPivotRelativeDQ
  rw [originalVVLastSwitchLeft_tangent, originalVVLastSwitchLeft_tangent]
  change (qAt K r * (residualPivotRelativeVelocity K r 1 0 *
        (residualCartanRelativeJet K r 1 (originalVVLastSwitchMiddle K r s)).snd) +
      eAtCoeff K r (originalVVLastSwitchMiddle K r s) * 0) * pAt K r -
    (qAt K r * (residualPivotRelativeVelocity K r 0 1 *
        (residualCartanRelativeJet K r 1 (originalVVLastSwitchMiddle K r s)).snd) +
      eAtCoeff K r (originalVVLastSwitchMiddle K r s) * 1) * qAt K r =
    -(qAt K r * eAtCoeff K r (originalVVLastSwitchMiddle K r s))
  unfold residualPivotRelativeVelocity
  ring

#print axioms originalVVLastSwitchLeft_tangent
#print axioms originalVVLastSwitchLeft_wedge_v
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient
end
