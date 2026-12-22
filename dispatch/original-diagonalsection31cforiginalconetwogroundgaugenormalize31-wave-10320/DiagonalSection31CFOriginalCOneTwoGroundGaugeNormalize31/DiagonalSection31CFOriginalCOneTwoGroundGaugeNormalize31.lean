import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoGroundGaugeJacobian31
import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoParentPositiveRange31
import HigherReconstruction.HRMarkedCFAffineDomain31
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The orientation-preserving ground-gauge transition is the literal
normalization of the very same positive parent configuration in the
frozen first-aerial CF chart. It does not change graph labels, replace
the ordered coordinate orientation, or renormalize the propagator. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

/-- Ground slots in their exact printed order, zero before one. -/
theorem cf31COneTwoParentPositive_groundGaugeNormalize31
    (X H D : ℝ) (hH : 0 < H) (hD : 0 < D) :
    let U := cf31COneTwoParentPositiveConfig31 X H D hH hD
    let C := (cfNormalizeAffine31 U).val
    let a := (X+D/2)/D
    let b := H/D
    (C (.inr 0),C (.inr 1)) = cf31COneTwoGroundGaugeToAerial31 (a,b) := by
  intro U C a b
  have e₀ : cf31COneTwoParentRawGround31 X D 0 = -X/2-D/2 := by
    unfold cf31COneTwoParentRawGround31
    have h : ((0 : Fin 2).val : ℝ) = 0 := by norm_num
    rw [h]
    ring
  have e₁ : cf31COneTwoParentRawGround31 X D 1 = -X/2+D/2 := by
    unfold cf31COneTwoParentRawGround31
    have h : ((1 : Fin 2).val : ℝ) = 1 := by norm_num
    rw [h]
    ring
  apply Prod.ext
  · change (cf31COneTwoParentRawGround31 X D 0-X/2)/H = -((X+D/2)/D)/(H/D)
    rw [e₀]
    field_simp [hH.ne',hD.ne'] <;> ring
  · change (cf31COneTwoParentRawGround31 X D 1-X/2)/H = (1-(X+D/2)/D)/(H/D)
    rw [e₁]
    field_simp [hH.ne',hD.ne'] <;> ring

#print axioms cf31COneTwoParentPositive_groundGaugeNormalize31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
