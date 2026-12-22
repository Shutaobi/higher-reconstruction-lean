import D5GeoKMOriginalResidualCanonicalCommonPivotTriple

/-!
The original graph transition on the *larger* slot open preserves the
same faithful map to the old dense graph. This is the typed input for
comparison with native restrictions of the two-chart Spec isomorphism.
-/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalSecondPivotLargeDense

open W4Universal UniversalResidual
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (r s : Fin 5) (hrs : r ≤ s) (J : Finset (Fin 4))
variable (hJ : changingSlots r s ⊆ J)

theorem originalLargeTransition_on_ambient (a : AmbientOverlap K J) :
    commonPivotTransitionAlg K r s hrs J hJ (localizedAmbientPivotRead K r J a) =
      localizedAmbientPivotRead K s J (partialAmbientSwitch K J (changingSlots r s) a) := by
  have hm : actualOverlapQuotReadEquiv K r J (commonOverlapMk K r J a) =
      localizedAmbientPivotRead K r J a :=
    actualOverlapQuotReadEquiv_mk K r J a
  rw [← hm]
  change actualOverlapQuotReadEquiv K s J
    (commonGraphTransition K r s hrs J hJ
      ((actualOverlapQuotReadEquiv K r J).symm
        (actualOverlapQuotReadEquiv K r J (commonOverlapMk K r J a)))) = _
  rw [RingEquiv.symm_apply_apply, commonGraphTransition_mk]
  exact actualOverlapQuotReadEquiv_mk K s J (partialAmbientSwitch K J (changingSlots r s) a)

theorem originalLargeTransition_dense (z : SwitchedPivot K r J) :
    localizedResidualSigma K s J (commonPivotTransitionAlg K r s hrs J hJ z) =
      localizedResidualSigma K r J z := by
  obtain ⟨a, ha⟩ := localizedAmbientPivotRead_surj K r J z
  rw [← ha, originalLargeTransition_on_ambient]
  have h := DFunLike.congr_fun (graphGamma_partial_transition K r s hrs J hJ) a
  simpa only [localizedGraphGamma_factor_pivot, RingHom.comp_apply] using h

#print axioms originalLargeTransition_on_ambient
#print axioms originalLargeTransition_dense

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalSecondPivotLargeDense
