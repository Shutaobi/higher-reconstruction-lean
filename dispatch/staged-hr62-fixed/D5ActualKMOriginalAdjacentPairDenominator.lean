import HROriginalKMOriginalAdjacentVPair

/-! Consecutive original pivots differ in exactly the jth projective
ratio. The true switched denominator is that original chart read. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalAdjacentVPair
open W4Universal UniversalResidual OriginalRatioAmbient
open OriginalRatioAmbient.HROriginalSecondPivotBands
universe u

theorem originalAdjacentVPair_slotBand (j : Fin 4) :
    slotBand j.castSucc j.succ = {j} := by
  ext k
  rw [slotBand_iff, Finset.mem_singleton]
  change ((k.val < j.val ∧ ¬ k.val < j.val + 1) ∨
    (k.val < j.val + 1 ∧ ¬ k.val < j.val)) ↔ k = j
  constructor
  · intro h
    apply Fin.ext
    omega
  · rintro rfl
    omega

theorem originalAdjacentVPair_denominator_ratio (K : Type u) [Field K] (j : Fin 4) :
    pivotSwitchDenominator K j.castSucc (slotBand j.castSucc j.succ) = projectiveValueAt K j.castSucc j := by
  rw [originalAdjacentVPair_slotBand, pivotSwitchDenominator, switchDenominator, Finset.prod_singleton,
    ambientResidualRead_X]

#print axioms originalAdjacentVPair_slotBand
#print axioms originalAdjacentVPair_denominator_ratio
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalAdjacentVPair
end
