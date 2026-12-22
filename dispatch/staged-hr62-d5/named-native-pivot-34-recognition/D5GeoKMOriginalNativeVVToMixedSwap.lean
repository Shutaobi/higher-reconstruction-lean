import D5GeoKMOriginalNativeVVToMixed
import D5GeoKMOriginalNativeVVSwap

/-! Reversing the two actual residual frames before restricting to
the same original sixth mixed intersection does not change the map. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
open CategoryTheory CategoryTheory.Limits
open W4Universal UniversalResidual HROriginalFirstUWireSide
open HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixPairSwapRing
open OriginalRatioAmbient OriginalRatioAmbient.HROriginalSecondPivotBands OriginalRatioAmbient.HROriginalSecondVAtlasPairs
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1}) (r s : Fin 5)

private theorem originalVVToOldMixed_pairSwap (K : Type u) [Field K] [CharZero K] (r s : Fin 5) :
    originalSixPairSwapRing K (some r) (some s) ≫ CommRingCat.ofHom (originalVVToOldMixed K r s) =
      CommRingCat.ofHom (originalVVToOldMixed K s r) := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change exactOldVDenseURead K (localizedResidualSigma K r (slotBand r s) (vAtlasTRing K r s a)) =
    exactOldVDenseURead K (localizedResidualSigma K s (slotBand s r) a)
  exact congrArg (exactOldVDenseURead K) (vAtlasTRing_dense K r s a)

theorem originalNativeVVToMixed_pairSwap :
    originalNativeVVSwap c i r s ≫ originalNativeVVToMixed c i r s = originalNativeVVToMixed c i s r := by
  apply (originalNativeVV_isPushout c i s r).hom_ext
  · rw [← Category.assoc, originalNativeVVSwap_old, Category.assoc, originalNativeVVToMixed_old,
      ← Category.assoc, originalVVToOldMixed_pairSwap, originalNativeVVToMixed_old]
  · simp only [← Category.assoc, originalNativeVVSwap_completed, originalNativeVVToMixed_completed]

#print axioms originalNativeVVToMixed_pairSwap
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
