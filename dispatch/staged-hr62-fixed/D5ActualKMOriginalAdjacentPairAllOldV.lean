import HROriginalKMOriginalAdjacentVPair

/-! The actual two adjacent overlap arrows agree on all old V
coordinates, including the ratio variable v, before either the simple
wall reduction or any completed residue specialization. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalAdjacentVPair
open W4Universal UniversalResidual OriginalRatioAmbient
open OriginalRatioAmbient.HROriginalSecondPivotBands OriginalRatioAmbient.HROriginalSecondVAtlasPairs
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem originalAdjacentVPair_same_entire_oldV (j : Fin 4) (a : OldVChart K) :
    originalAdjacentVPairRight K j (oldToResidual K j.succ a) =
      originalAdjacentVPairLeft K j (oldToResidual K j.castSucc a) := by
  apply localizedResidualSigma_injective K j.castSucc (slotBand j.castSucc j.succ)
  change localizedResidualSigma K j.castSucc (slotBand j.castSucc j.succ)
      (vAtlasTRing K j.castSucc j.succ
        (openSwitchedPivot K j.succ (slotBand j.succ j.castSucc) (oldToResidual K j.succ a))) =
    localizedResidualSigma K j.castSucc (slotBand j.castSucc j.succ)
      (openSwitchedPivot K j.castSucc (slotBand j.castSucc j.succ) (oldToResidual K j.castSucc a))
  rw [vAtlasTRing_dense, pivot_localized_read_old, pivot_localized_read_old]

theorem originalAdjacentVPair_same_all_coefficients (j : Fin 4) (a : W4Universal.Cartan K) :
    originalAdjacentVPairRight K j (eAtCoeff K j.succ a) =
      originalAdjacentVPairLeft K j (eAtCoeff K j.castSucc a) := by
  simpa only [oldToResidual_C] using originalAdjacentVPair_same_entire_oldV K j (oldVCoeff K a)

#print axioms originalAdjacentVPair_same_entire_oldV
#print axioms originalAdjacentVPair_same_all_coefficients
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalAdjacentVPair
end
