import D5ActualKMSpinPlusWallV2AmbientReindexData
import D5ActualIndependentOldOriginPullbackCompare

/-! Reindex the frozen actual V₂ polynomial pushout before flipping it.
This is the same ordering as the checked original Cartan-origin proof. -/
open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open UniversalResidual HROriginalKMOriginalCartanBase HROriginalKMNativeSpecPushout
universe u
variable (K : Type u) [Field K]

private theorem actualKMSpinPlusWallV2Ambient_preflip :
    IsPushout (CommRingCat.ofHom (actualKMSpinPlusWallV2ActualCartan K))
      (CommRingCat.ofHom (actualKMSpinPlusWallRead K))
      (CommRingCat.ofHom (actualKMSpinPlusWallV2AmbientRead K))
      (CommRingCat.ofHom (MvPolynomial.C : ActualKMSpinPlusWallBase K →+* ActualKMSpinPlusWallVPlane K)) := by
  rw [actualKMSpinPlusWallV2AmbientRead_factor]
  exact originalOrigin_reindex_pushout_left
    (A := OriginalParameters K) (B := OriginalResidualPolynomial K) (C := ActualKMSpinPlusWallBase K)
    (D := ActualKMSpinPlusWallVPlane K) (E := EAt K 2)
    (actualKMSpinPlusWallV2PolynomialEquiv K) (actualKMSpinPlusWallV2ActualCartan K)
    (MvPolynomial.C : OriginalParameters K →+* OriginalResidualPolynomial K)
    (actualKMSpinPlusWallRead K) (actualKMSpinPlusWallV2PolynomialRead K)
    (MvPolynomial.C : ActualKMSpinPlusWallBase K →+* ActualKMSpinPlusWallVPlane K)
    (actualKMSpinPlusWallV2PolynomialIsPushout K) (actualKMSpinPlusWallV2Cartan_exact K)

theorem actualKMSpinPlusWallV2Ambient_isPushout :
    IsPushout (CommRingCat.ofHom (actualKMSpinPlusWallRead K))
      (CommRingCat.ofHom (actualKMSpinPlusWallV2ActualCartan K))
      (CommRingCat.ofHom (MvPolynomial.C : ActualKMSpinPlusWallBase K →+* ActualKMSpinPlusWallVPlane K))
      (CommRingCat.ofHom (actualKMSpinPlusWallV2AmbientRead K)) :=
  (actualKMSpinPlusWallV2Ambient_preflip K).flip

#print axioms actualKMSpinPlusWallV2Cartan_exact
#print axioms actualKMSpinPlusWallV2Ambient_isPushout
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
